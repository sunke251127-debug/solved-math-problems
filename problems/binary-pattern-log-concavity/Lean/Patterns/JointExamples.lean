import Patterns.JointSwitch
import Patterns.SecondEndpoints

/-!
# Consequences of the negative second-order certificates

For each of 26 cutoff pairs the first violation stabilizes at one
fixed finite center to the right of the root. Identifying the deepest
violation additionally uses a local cover, without transversality.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Second

theorem negative_stable {P K : ℕ} (hc : negativeCases P K) :
    ∃! t : ℝ, 0 < t ∧ firstCoeff P (firstOddAtLeast K) t = 0 ∧
      t ∉ valid P K ∧ stable P K t ∧ (RightCover P K t → fixedMinimum P K t) := by
  have hp : 1 ≤ P := by unfold negativeCases at hc; omega
  have hk : 1 ≤ K := by unfold negativeCases at hc; omega
  have := le_firstOddAtLeast K
  have hj : P < firstOddAtLeast K := by unfold negativeCases at hc; omega
  obtain ⟨t,⟨ht,he,⟨_,hb,hg⟩,_⟩,_⟩ := strict_endpoint hc
  have hx : t ∉ valid P K := fun h => hb.2.not_ge (hg.2 h)
  obtain ⟨r,_,hu⟩ := (root_iff (j:=firstOddAtLeast K) hp (by omega)).mpr hj
  exact ⟨t,⟨ht,he,hx,fixed_first_of_failure hp hk ht hx,
    fixed_of_failure hp hk ht.le hx⟩,fun s h =>
      (hu s ⟨h.1,h.2.1⟩).trans (hu t ⟨ht,he⟩).symm⟩

end Patterns.Weighted.Joint
