import TreeIntrinsic
import DuoGeo

/-! The five classes partition all minimizers as actual shapes, with an intrinsic test for the star. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open World

def Class12 (s : Kind12) (A : Finset Pt) : Prop :=
  Optimal A 12 ∧ ∃ D : World, D.A=A ∧ ∃ r, D.Tree12 r s

theorem Congruent.class12 {s : Kind12} (p : Congruent A B) (h : Class12 s A) :
    Class12 s B := by
  obtain ⟨a,D,rfl,i,t⟩ := h
  have u := p.convey a
  obtain ⟨c,F,e⟩ := p
  obtain ⟨M,m⟩ := u.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr u.1,m⟩
  obtain ⟨j,r⟩ := place_area (D:=D) (E:=E) e i
  exact ⟨u,E,rfl,j,place_tree12 e a u r t⟩

theorem Class12.read {D : World} {s : Kind12} (h : Class12 s D.A) :
    ∃ r, D.Tree12 r s := by
  obtain ⟨a,E,e,i,t⟩ := h
  have b : Optimal E.A 12 := e.symm ▸ a
  obtain ⟨⟨r,v⟩,w,_⟩ := D.unique_tree_twelve a
  have q := tree12_intrinsic b a (show Congruent E.A D.A by rw [e];exact Congruent.refl _) t w
  exact ⟨r,q.symm ▸ w⟩

theorem partition12 : Optimal A 12 ↔ ∃! s, Class12 s A := by
  constructor
  · intro a
    obtain ⟨M,m⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
    obtain ⟨⟨r,c⟩,h,_⟩ := D.unique_tree_twelve a
    refine ⟨c,⟨a,D,rfl,r,h⟩,?_⟩
    intro t b
    obtain ⟨i,v⟩ := Class12.read (D:=D) b
    exact (Tree12.unique a v h).2
  rintro ⟨_,a,_⟩
  exact a.1

end Hex.Honey
