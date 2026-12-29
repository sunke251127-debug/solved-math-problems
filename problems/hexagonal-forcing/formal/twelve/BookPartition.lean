import BookMotion
import BookCoverage

/-! Each order-ten optimum realizes exactly one of the 32 full weighted incidence frames, for every perfect matching. Distinct frames are distinguished by the short key. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

open scoped Classical

variable {D E : World} {x y : Frame} {A B : Finset Pt}

theorem separate (h : x ∈ shelf) (k : y ∈ shelf) (p : key x=key y) : x=y :=
  by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp k
    let r : Fin shelf.length → Fin (shelf.map key).length :=
      fun a => ⟨a.val,by rw [List.length_map];exact a.isLt⟩
    have e : (shelf.map key).get (r i)=(shelf.map key).get (r j) := by
      simp only [List.get_eq_getElem,List.getElem_map]
      exact p
    exact congrArg shelf.get (Fin.ext (congrArg Fin.val (distinct_keys.get_inj_iff.mp e)))

theorem same_frame (a : Optimal D.A 10) (b : Optimal E.A 10)
    (t : Congruent D.A E.A) (u : x ∈ shelf) (v : y ∈ shelf)
    (h : Realizes D x) (l : Realizes E y) : x=y := by
  apply separate u v
  rw [key_read a h,key_read b l,intrinsic_congr t]

def Exhibits (A : Finset Pt) (x : Frame) : Prop :=
  Optimal A 10 ∧ x ∈ shelf ∧ ∀ D : World, D.A=A → Realizes D x

theorem frame_by_key (a : Optimal D.A 10) (u : x ∈ shelf) :
    Realizes D x ↔ key x=intrinsic D := by
  refine ⟨key_read a,fun e => ?_⟩
  obtain ⟨y,v,l⟩ := cover_shelf D a
  rwa [separate u v (e.trans (key_read a l).symm)]

theorem by_matching (a : Optimal D.A 10) (u : x ∈ shelf) (v : Realizes D x) :
    Exhibits D.A x := by
  refine ⟨a,u,fun E e => ?_⟩
  have b : Optimal E.A 10 := e.symm ▸ a
  apply (frame_by_key b u).mpr
  exact (key_read a v).trans (intrinsic_congr (by rw [e];exact Congruent.refl _))

theorem unique_frame (a : Exhibits A x) (b : Exhibits B y) (e : Congruent A B) :
    x=y := by
  obtain ⟨M,p⟩ := a.1.2.1
  obtain ⟨N,q⟩ := b.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,q⟩
  exact same_frame (D:=D) (E:=E) a.1 b.1 e a.2.1 b.2.1 (a.2.2 D rfl) (b.2.2 E rfl)

theorem partition : Optimal A 10 ↔ ∃! x : Frame, Exhibits A x := by
  refine ⟨fun a => ?_,fun h => ?_⟩
  · obtain ⟨M,m⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
    obtain ⟨x,h,w⟩ := cover_shelf D a
    have z := by_matching (D:=D) a h w
    exact ⟨x,z,fun _ q => unique_frame q z (Congruent.refl _)⟩
  obtain ⟨_,h,_⟩ := h
  exact h.1

end Hex.Honey.Books
