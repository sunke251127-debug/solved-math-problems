import BookPartition

/-! Equality up to relabeling of both the regions and the shared terminals. The numbers of private terminals follow from the region sizes and degrees. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {D : World} {i j : D.Area}

variable {D E : World} {x y : Frame}

def CommonTree (D E : World) : Prop :=
  ∃ w, ∃ P : Numbering D w, ∃ Q : Numbering E w, actualBook P=actualBook Q

theorem recover_tree (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ intrinsic D=intrinsic E := by
  constructor
  · rintro ⟨w,P,Q,t⟩
    obtain ⟨_,_,L,_,_,e⟩ := candidate P a
    have g : Realizes D (w,L) := ⟨P,e⟩
    have h : Realizes E (w,L) := ⟨Q,e.trans t⟩
    exact (key_read a g).symm.trans (key_read b h)
  intro v
  obtain ⟨x,m,P,t⟩ := cover_shelf D a
  have z : key x=intrinsic E :=
    (key_read (x:=x) a ⟨P,t⟩).trans v
  obtain ⟨Q,r⟩ := (frame_by_key b m).mpr z
  exact ⟨_,P,Q,t.symm.trans r⟩

theorem same_tree_iff (h : Exhibits D.A x) (l : Exhibits E.A y) :
    CommonTree D E ↔ x=y := by
  rw [recover_tree h.1 l.1,← key_read h.1 (h.2.2 D rfl),← key_read l.1 (l.2.2 E rfl)]
  exact ⟨separate h.2.1 l.2.1,congrArg key⟩

theorem tree_is_intrinsic (a : Optimal D.A 10) (b : Optimal E.A 10)
    (e : Congruent D.A E.A) : CommonTree D E :=
  (recover_tree a b).mpr (intrinsic_congr e)

theorem forget_weights (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ profiles D=profiles E ∧ (HasLeaf D ↔ HasLeaf E) := by
  rw [recover_tree a b,intrinsic,intrinsic,Prod.mk.injEq]
  simp

end Hex.Honey.Books
