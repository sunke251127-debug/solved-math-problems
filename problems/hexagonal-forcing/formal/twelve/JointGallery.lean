import JointMotion
import JointExample

/-! A collection displaying all possible joint signatures must contain at least 23 mutually incongruent shapes and at least 1712 cells in total. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {x y : Signature} {f : Signature → Finset Pt} {C : Finset (Finset Pt)}

theorem exhibits_move (u : exhibits A x) (e : Congruent A B) : exhibits B x := by
  have t := e.convey u.2.1
  have v : carries B x :=
    ⟨mode_congruent e u.1 u.2.1 u.2.2.1,u.2.2.2.move e⟩
  exact ⟨by rw [t.2.2.1];exact u.1,by rw [t.2.2.1];exact t,v⟩

def Complete (C : Finset (Finset Pt)) :=
  ∀ x ∈ catalogue, ∃ A ∈ C, exhibits A x

def Selection (f : Signature → Finset Pt) :=
  ∀ x ∈ catalogue, exhibits (f x) x

theorem separate_examples (h : Selection f)
    (m : x∈catalogue) (n : y∈catalogue) (e : Congruent (f x) (f y)) : x=y :=
  one_label (exhibits_move (h x m) e) (h y n)

theorem select_inj (h : Selection f) : Set.InjOn f (↑catalogue) := by
  intro x m y n e
  have u := h x m
  rw [e] at u
  exact one_label u (h y n)

theorem cost_selection (h : Selection f) :
    1712≤∑ x ∈ catalogue, (f x).card ∧
    ((∑ x ∈ catalogue, (f x).card)=1712 ↔ ∀ x ∈ catalogue, forcing (f x)=debut x) := by
  have l (x : Signature) (m : x∈catalogue) := (min_example (h x m)).1
  rw [← debut_sum]
  refine ⟨sum_le_sum l,?_⟩
  rw [eq_comm,sum_eq_sum_iff_of_le l]
  exact forall_congr' (fun x => forall_congr' (fun m =>
    eq_comm.trans (min_example (h x m)).2))

theorem gallery_lower (h : Complete C) :
    23≤C.card ∧ 1712≤∑ A ∈ C, A.card ∧
    ∃ f, Selection f ∧ catalogue.image f ⊆ C ∧
      ∀ x ∈ catalogue, ∀ y ∈ catalogue, Congruent (f x) (f y) → x=y := by
  choose! f b t using h
  have l : catalogue.image f ⊆ C := image_subset_iff.mpr b
  have v := card_le_card l
  rw [card_image_of_injOn (select_inj t),catalogue_size] at v
  refine ⟨v,?_,f,t,l,fun _ m _ n => separate_examples t m n⟩
  apply le_trans _ (sum_le_sum_of_subset l)
  rw [sum_image (select_inj t)]
  exact (cost_selection t).1

theorem gallery_exact :
    ∃ C, Complete C ∧ C.card=23 ∧ (∑ A ∈ C, A.card)=1712 := by
  choose! f h u using (fun x (m : x∈catalogue) => earliest m)
  refine ⟨catalogue.image f,fun x m => ⟨f x,mem_image_of_mem _ m,h x m⟩,?_,?_⟩
  · rw [card_image_of_injOn (select_inj h),catalogue_size]
  rw [sum_image (select_inj h)]
  exact (cost_selection h).2.mpr u

end Ternary

end Hex.Honey
