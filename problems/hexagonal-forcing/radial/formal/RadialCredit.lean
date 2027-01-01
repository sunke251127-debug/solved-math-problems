import RadialGuard
import Charged

/-! A simultaneous lower bound at an arbitrary finite list of disjoint attachment sites. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial

def locked : List Plug → Finset V
  | [] => ∅
  | x::xs => verts x.area ∪ locked xs

noncomputable def owed (f : State) : List Plug → ℕ
  | [] => 0
  | x::xs => toll (verts x.area) x.bit f + owed f xs

variable {x : Plug} {L : List Plug} {P : Patch} {A X : Finset Pt} {k l : ℕ}

theorem locked_iff {v : V} : v ∈ locked L ↔ ∃ p ∈ L, v ∈ verts p.area := by
  induction L with
  | nil => simp [locked]
  | cons x L ih =>
    rw [locked,mem_union,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

structure Stand (A : Finset Pt) (L : List Plug) (k : ℕ) : Prop where
  flat : Flat A
  site : ∀ p ∈ L, Flat p.area ∧ p.area ⊆ A
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    (∀ p ∈ L, Held P (verts p.area) ∧ Permits P (verts p.area) p.bit) ∧
    ∀ f, Legal P f → HeldAt P (locked L) (k-owed f L) f

theorem Stand.add (a : Stand A (x::L) k) (b : BranchCredit x.area X x.bit l)
    (gap : Apart (A \ x.area) X) (far : ∀ y ∈ L, Apart x.area y.area) :
    Stand (A ∪ X) L (k+l) := by
  obtain ⟨P,p,pf,mark,cost⟩ := a.witness
  obtain ⟨Q,q,qf,uniform,free⟩ := b.witness
  obtain ⟨keep,relax⟩ := mark x List.mem_cons_self
  obtain ⟨flat,sub⟩ := a.site x List.mem_cons_self
  have meet := CommonDisk.meet flat sub gap
  have eq : A ∪ (x.area ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr sub]
  have c := meet.join a.flat b.flat
  rw [eq] at c
  have ov := meet.overlap_at p q pf qf keep uniform
  have oe := overlay_cells (U:=verts x.area) p q
  rw [eq] at oe
  have site (y) (m : y ∈ L) := a.site _ (List.mem_cons_of_mem x m)
  have aux (y) (m : y ∈ L) (v) (u : v ∈ verts y.area) : Live P.C v := by
    rw [p,← live_repr]
    exact verts_mono (site y m).2 u
  refine ⟨c,fun y m => ⟨(site _ m).1,(site _ m).2.trans subset_union_left⟩,
    _,oe,ov.perfect,?_,?_⟩
  · intro y m
    obtain ⟨t,r⟩ := mark _ (List.mem_cons_of_mem _ m)
    exact ⟨ov.hold_next t (aux y m) (far _ m).vertices,
      ov.permit_next r (aux y m) (far _ m).vertices⟩
  have live : ∀ v ∈ locked L, Live P.C v := by
    intro v m
    obtain ⟨y,t,u⟩ := locked_iff.mp m
    exact aux _ t _ u
  have dis : Disjoint (verts x.area) (locked L) := by
    apply disjoint_left.mpr
    intro v w m
    obtain ⟨y,t,u⟩ := locked_iff.mp m
    exact disjoint_left.mp (far _ t).vertices w u
  intro f h S small
  obtain ⟨i,j⟩ := ov.legal.mp h
  have charge := cost f i
  rw [locked,owed] at charge
  exact ov.add_at h relax charge (free f j) live dis S (by omega)

theorem Stand.end_at (a : Stand A [] k) (hk : 1≤k) (size : A.card=H k) :
    Optimal A k := by
  obtain ⟨P,p,pf,_,cost⟩ := a.witness
  refine needed_optimum hk size a.flat p pf ?_
  intro f h S t
  obtain ⟨g,e,x,r,_⟩ := cost f h S (by simpa [owed] using t)
  exact ⟨g,e,x,r⟩

end Radial
end Hex.Honey
