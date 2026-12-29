import QuietChange
import Extend
import Charged

/-! Attaching several patches at sockets on one common uniform block.
Interfaces may overlap. We retain the central matching throughout. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

structure PivotAt (P : Patch) (Z : Finset V) (b : Bool) (k : ℕ) : Prop where
  perfect : Perfect P
  live : ∀ v ∈ Z, Live P.C v
  same : UniformOn P Z
  reset : Permits P Z b
  cost : OpenCost P Z b k

theorem PivotAt.need (u : PivotAt P Z b k) : Need P k := by
  intro f h s t
  obtain ⟨g,q,w,y,_⟩ := u.cost f h s t
  exact ⟨g,q,w,y⟩

theorem pivot_start (p : Perfect P) (l : ∀ v ∈ Z, Live P.C v)
    (q : UniformOn P Z) (z : Permits P Z b)
    (w : ∃ v, Live P.C v ∧ v ∉ Z) : PivotAt P Z b 1 := by
  refine ⟨p,l,q,z,?_⟩
  intro f _ s d
  rw [card_eq_zero.mp (by omega : s.card=0)]
  by_cases h : ∃ v, Live P.C v ∧ b ≠ f v
  · exact ⟨fun _ => b,legal_const P b,by simp,h,.inr (by simp)⟩
  obtain ⟨v,m,n⟩ := w
  have hv : b=f v := Classical.byContradiction fun u => h ⟨v,m,u⟩
  let g : State := fun v => if v ∈ Z then b else !b
  have u (v) (m : v ∈ Z) : g v=b := if_pos m
  refine ⟨g,z _ (legal_const P (!b)) _ (fun _ _ n => if_neg n) u,by simp,
    ⟨v,m,?_⟩,.inr u⟩
  rw [← hv,show g v=(!b) from if_neg n]
  cases b <;> decide

namespace OverlapAt
variable (a : OverlapAt P Q U)
include a

theorem keep_pivot (z : Permits P U b) (y : PivotAt Q Z b l)
    (h : U ⊆ Z) (r : OpenCost (overlay P Q U) Z b m) : PivotAt (overlay P Q U) Z b m := by
  refine ⟨a.perfect,fun v m => live_union.mpr (.inr (y.live _ m)),
  fun f e => y.same f (a.legal.mp e).2,?_,r⟩
  intro f m g t w
  obtain ⟨i,j⟩ := a.legal.mp m
  refine a.legal.mpr ⟨z f i g ?_ (fun _ r => w _ (h r)),
    y.reset f j g (fun _ r => t _ (live_union.mpr (.inr r))) w⟩
  intro v r u
  exact t _ (live_union.mpr (.inl r)) (fun p => u ((a.common v).mp ⟨r,y.live _ p⟩))

theorem grow_at (z : Permits P U b) (h : U ⊆ Z) (w₀ : ∀ v ∈ Z, Live Q.C v)
    (m : Legal (overlay P Q U) f) (x : HeldAt P U k f) (y : FreeAt Q Z b l f) :
    FreeAt (overlay P Q U) Z b (k+l) f := by
  intro s t
  obtain ⟨i,j⟩ := a.legal.mp m
  have sz := card_filter_add_card_filter_not (s:=s) (Live Q.C)
  by_cases r : (s.filter (Live Q.C)).card<l
  · obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := y _ r
    let g' : State := fun v => if Live Q.C v then g v else f v
    have onQ (v) (h : Live Q.C v) : g' v=g v := if_pos h
    have off (v) (h : ¬ Live Q.C v) : g' v=f v := if_neg h
    have keep (v) (p : Live P.C v) (nu : v ∉ U) : g' v=f v :=
      off v (fun l => nu ((a.common v).mp ⟨p,l⟩))
    refine ⟨g',a.legal.mpr ⟨?_,e.eqOn a.rp onQ⟩,?_,⟨v,live_union.mpr (.inr w),?_⟩,?_⟩
    · rcases u with u|u
      · apply i.eqOn a.lp
        intro p z
        by_cases b : p ∈ U
        · exact (onQ p ((a.common p).mpr b).2).trans (u p (h b))
        exact keep _ z b
      exact z _ i _ keep (fun v b => (onQ v ((a.common _).mpr b).2).trans (u v (h b)))
    · intro v m _
      by_cases b : Live Q.C v
      · exact (onQ v b).trans (q v (mem_filter.mpr ⟨m,b⟩) b)
      exact off v b
    · rw [onQ _ w]
      exact n
    rcases u with u|u
    · exact .inl (fun v r => (onQ v (w₀ _ r)).trans (u _ r))
    exact .inr (fun v r => (onQ v (w₀ _ r)).trans (u _ r))
  obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := x (s.filter fun v => ¬ Live Q.C v) (by omega)
  let g' : State := fun v => if Live Q.C v then f v else g v
  have onP (p) (r : Live P.C p) : g' p=g p := by
    by_cases b : Live Q.C p
    · exact (if_pos b).trans (u p ((a.common _).mp ⟨r,b⟩)).symm
    exact if_neg b
  refine ⟨g',a.legal.mpr ⟨e.eqOn a.lp onP,j.eqOn a.rp (fun _ l => if_pos l)⟩,
    ?_,⟨v,live_union.mpr (.inl w),?_⟩,.inl (fun v b => if_pos (w₀ _ b))⟩
  · intro v m b
    by_cases o : Live Q.C v
    · exact if_pos o
    exact (if_neg o).trans (q v (mem_filter.mpr ⟨m,o⟩) ((live_union.mp b).resolve_right o))
  rw [onP _ w]
  exact n

theorem grow_pivot (z : Permits P U b) (x : FixedCost P U k)
    (y : PivotAt Q Z b l) (h : U ⊆ Z) :
    PivotAt (overlay P Q U) Z b (k+l) := by
  apply a.keep_pivot z y h
  intro f m
  obtain ⟨p,q⟩ := a.legal.mp m
  exact a.grow_at z h y.live m (x f p) (y.cost f q)

end OverlapAt
end Hex.Honey
