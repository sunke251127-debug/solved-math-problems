import SignatureList

/-! The 48 consecutive orders in one full period give exactly 23,21,2,2 cases with three, four, five and six possible symmetry types. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

def slots (r : ℕ) := (range 48).filter (fun i => (spectrumSet (i+4)).card=r)

theorem first_counts : (spectrumSet 1).card=1 ∧ (spectrumSet 2).card=1 ∧
    (spectrumSet 3).card=3 := by decide +kernel

theorem periodic_counts :
    (slots 3).card=23 ∧ (slots 4).card=21 ∧ slots 5={14,47} ∧ slots 6={2,26} := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem count_range (m : 4≤k) : 3≤(spectrumSet k).card ∧ (spectrumSet k).card≤6 := by
  rw [standard_order m]
  exact (by decide +kernel : ∀ i ∈ range 48,
    3≤(spectrumSet (i+4)).card ∧ (spectrumSet (i+4)).card≤6) _ (mem_range.mpr (by omega))

theorem five_types (m : 4≤k) :
    (spectrumSet k).card=5 ↔ k%48=3 ∨ k%48=18 := by
  have t : (k-4)%48 ∈ slots 5 ↔ (spectrumSet k).card=5 := by
    rw [slots,mem_filter,standard_order m]
    exact and_iff_right (mem_range.mpr (by omega))
  rw [← t,periodic_counts.2.2.1,mem_insert,mem_singleton]
  omega

end PointGroup

end Hex.Honey
