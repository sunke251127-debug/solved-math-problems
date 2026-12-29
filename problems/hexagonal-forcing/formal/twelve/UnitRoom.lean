import ReadyTail
import FrameReady

/-! A four-cell connecting room has only constant legal states. A one-block quotient is enough to check this property. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}
variable {k l m : ℕ} {Z J : Finset V} {f : State}


open Grow
theorem QuotientData.single {h n d : ℕ} (M : QuotientData h n 1 d) {L K : List Pt}
    (p : 0<h) (r : M.toLayout.lists L) (s : M.Correct)
    (e : M.Good) (u : same L K=true) : SingleBlock K.toFinset := by
  rw [← same_iff.mp u]
  have w := M.toLayout.exact_cells r
  obtain ⟨A,_,y,t⟩ := (M.toLayout.shell p s).flat
  have i : A=L.toFinset := by ext v;exact Iff.of_eq (congrFun (y.symm.trans w) v)
  refine ⟨i ▸ t,_,w,M.toMesh.physical e.valid,?_⟩
  intro f a v h x l
  obtain ⟨g,_,o⟩ := M.read e f a
  have live (j) (m : j ∈ verts L.toFinset) : Live M.inside j := by
    rw [w,← live_repr]
    exact m
  rw [o v (live v h),o x (live x l),Subsingleton.elim (M.block v) (M.block x)]

theorem ReadyTail.through (p : ReadyTail (S ∪ X) S b k) (q : SingleBlock A)
    (s : S ⊆ A) (t : T ⊆ A) (f : Apart (A \ S) X) (v : Disjoint T X) :
    BranchCredit T (X ∪ (A \ T)) b k := by
  have a := CommonDisk.meet p.one s f
  have w : CommonDisk (S ∪ X) A S := by
    exact ⟨p.one,(inter_comm ..).trans a.cells,(inter_comm ..).trans a.points,
      (inter_comm ..).trans a.sides⟩
  apply p.terminal q w t (disjoint_union_right.mpr ⟨v,disjoint_sdiff_self_right⟩)
  ext x
  have i : x ∈ S → x ∈ A := fun z => s z
  have j : x ∈ T → x ∈ A := fun z => t z
  simp only [mem_union,mem_sdiff]
  tauto

end Hex.Honey
