import Overlay

/-! A pin bound with some vertex values held fixed and a one-sided
pin bound on an adjoining piece. The latter may silence its port. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

def Permits (P : Patch) (U : Finset V) (b : Bool) :=
  ∀ f, Legal P f → ∀ g, (∀ v, Live P.C v → v ∉ U → g v=f v) →
    (∀ v ∈ U, g v=b) → Legal P g

def FixedCost (P : Patch) (U : Finset V) (k : ℕ) :=
  ∀ f, Legal P f → ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
      (∃ v, Live P.C v ∧ g v ≠ f v) ∧ (∀ v ∈ U, g v=f v)

def OpenCost (P : Patch) (U : Finset V) (b : Bool) (k : ℕ) :=
  ∀ f, Legal P f → ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
      (∃ v, Live P.C v ∧ g v ≠ f v) ∧
      ((∀ v ∈ U, g v=f v) ∨ (∀ v ∈ U, g v=b))

theorem FixedCost.need (a : FixedCost P U k) : Need P k := by
  intro f h s t
  obtain ⟨g,q,w,y,_⟩ := a f h s t
  exact ⟨g,q,w,y⟩

namespace OverlapAt
variable (a : OverlapAt P Q U)
include a

theorem outside (h : ∀ v ∈ Z, Live P.C v) (d : Disjoint U Z) (m : v ∈ Z) :
    ¬ Live Q.C v :=
  fun t => disjoint_left.mp d ((a.common v).mp ⟨h v m,t⟩) m

theorem hold_next (z : Held P Z) (h : ∀ v ∈ Z, Live P.C v)
    (d : Disjoint U Z) : Held (overlay P Q U) Z := by
  rintro p q (m|m)
  · exact z _ _ m.1
  have e := a.rp.adjacent _ _ m
  exact ⟨fun t => (a.outside h d t (black e)).elim,fun t => (a.outside h d t (white e)).elim⟩

theorem permit_next (z : Permits P Z c) (h : ∀ v ∈ Z, Live P.C v)
    (d : Disjoint U Z) : Permits (overlay P Q U) Z c := by
  intro f m g t w
  obtain ⟨i,j⟩ := a.legal.mp m
  exact a.legal.mpr ⟨z f i g (fun _ r => t _ (live_union.mpr (.inl r))) w,
    j.eqOn a.rp (fun v r => t v (live_union.mpr (.inr r)) (fun b => a.outside h d b r))⟩

theorem add (z : Permits P U b) (x : FixedCost P (U ∪ Z) k) (y : OpenCost Q U b l)
    (h : ∀ v ∈ Z, Live P.C v) (d : Disjoint U Z) :
    FixedCost (overlay P Q U) Z (k+l) := by
  intro f m s t
  obtain ⟨i,j⟩ := a.legal.mp m
  have sz := card_filter_add_card_filter_not (s:=s) (Live Q.C)
  by_cases r : (s.filter (Live Q.C)).card<l
  · obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := y f j _ r
    let g' : State := fun v => if Live Q.C v then g v else f v
    have onQ (v) (h : Live Q.C v) : g' v=g v := if_pos h
    have off (v) (h : ¬ Live Q.C v) : g' v=f v := if_neg h
    have keep (v) (p : Live P.C v) (nu : v ∉ U) : g' v=f v :=
      off v (fun l => nu ((a.common v).mp ⟨p,l⟩))
    refine ⟨g',a.legal.mpr ⟨?_,e.eqOn a.rp onQ⟩,?_,⟨v,live_union.mpr (.inr w),?_⟩,fun v b => off v (a.outside h d b)⟩
    · rcases u with u|u
      · apply i.eqOn a.lp
        intro p z
        by_cases b : p ∈ U
        · exact (onQ p ((a.common p).mpr b).2).trans (u p b)
        exact keep _ z b
      exact z _ i _ keep (fun v b => (onQ v ((a.common _).mpr b).2).trans (u v b))
    · intro v m _
      by_cases b : Live Q.C v
      · exact (onQ v b).trans (q v (mem_filter.mpr ⟨m,b⟩) b)
      exact off v b
    rw [onQ _ w]
    exact n
  obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := x f i (s.filter fun v => ¬ Live Q.C v) (by omega)
  let g' : State := fun v => if Live Q.C v then f v else g v
  have onP (p) (r : Live P.C p) : g' p=g p := by
    by_cases b : Live Q.C p
    · exact (if_pos b).trans (u p (mem_union_left _ ((a.common _).mp ⟨r,b⟩))).symm
    exact if_neg b
  refine ⟨g',a.legal.mpr ⟨e.eqOn a.lp onP,j.eqOn a.rp (fun _ l => if_pos l)⟩,
    ?_,⟨v,live_union.mpr (.inl w),?_⟩,fun v b => (onP _ (h _ b)).trans (u _ (mem_union_right _ b))⟩
  · intro v m b
    by_cases o : Live Q.C v
    · exact if_pos o
    exact (if_neg o).trans (q v (mem_filter.mpr ⟨m,o⟩) ((live_union.mp b).resolve_right o))
  rw [onP _ w]
  exact n

end OverlapAt
end Hex.Honey
