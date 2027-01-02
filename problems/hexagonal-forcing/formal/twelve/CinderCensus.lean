import CinderSteps

/-! Exact counts for one, two and three available groupings as bounded weighted partition sums. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

theorem shell_keys (n : ℕ) :
    records n 1=(box n 5 5 3 1).image (staircase 0 0) := by
  ext ⟨i,j,k⟩
  rw [records_mem,shell_mem]
  exact ⟨And.left,fun p => ⟨p,(sorted_count p).2.2.1⟩⟩

theorem middle_keys (n : ℕ) :
    records n 2=(box n 7 5 3 2).image (staircase 0 1) ∪ (wall n).image (staircase 1 0) := by
  ext ⟨x,y,z⟩
  rw [records_mem,mem_union,middle_mem,corner_mem]
  suffices (SortedFit n x y z ∧ Second n x y z) ↔
      (0<x ∧ x≤y ∧ y<z ∧ 2*x+y+2*z≤n) ∨ (0<x ∧ x<y ∧ y=z ∧ x+4*y≤n) by
    rw [← this]
    exact and_congr_right fun p => (sorted_count p).1
  unfold SortedFit Second
  omega

theorem outer_split (n : ℕ) :
    Disjoint ((box n 7 5 3 2).image (staircase 0 1)) ((wall n).image (staircase 1 0)) := by
  apply disjoint_left.mpr
  rintro ⟨i,j,k⟩ h e
  rw [middle_mem] at h
  rw [corner_mem] at e
  omega

theorem inner_keys (n : ℕ) :
    records n 3=(box n 11 5 4 2).image (staircase 1 1) := by
  ext ⟨i,j,k⟩
  rw [records_mem,inner_mem]
  exact and_congr_right fun p => (sorted_count p).2.1

theorem exact_counts (n : ℕ) :
    (observationSet n 1).card=(box n 5 5 3 1).card ∧
    (observationSet n 2).card=(box n 7 5 3 2).card+(wall n).card ∧
    (observationSet n 3).card=(box n 11 5 4 2).card := by
  rw [observationSet_card,observationSet_card,observationSet_card,shell_keys,middle_keys,inner_keys,
    card_union_of_disjoint (outer_split n)]
  simp only [card_image_of_injective _ (stairs_inj _ _),and_self]

theorem ceiling (n : ℕ) : observationSet n 4=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Z h
  obtain ⟨⟨i,j,k⟩,p,_⟩ := mem_image.mp h
  obtain ⟨f,g⟩ := records_mem.mp p
  have := (sorted_count f).2.2.2
  omega

end Shores.Five
end Hex.Honey
