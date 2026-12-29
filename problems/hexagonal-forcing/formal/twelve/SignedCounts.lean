import SignedPeriod

/-! Number of symmetry types refined by the action of a reflection on the two vertex colours. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

def fineSlots (r : ℕ) := (range 48).filter (fun i => (details (i+5)).card=r)

theorem early_fine_counts : (details 1).card=1 ∧ (details 2).card=1 ∧
    (details 3).card=3 ∧ (details 4).card=4 := by decide +kernel

theorem fine_frequencies :
    (fineSlots 3).card=10 ∧ (fineSlots 4).card=15 ∧ (fineSlots 5).card=19 ∧
    fineSlots 6={13,46} ∧ fineSlots 7={1,25} := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem fine_range (m : 5≤k) : 3≤(details k).card ∧ (details k).card≤7 := by
  rw [fine_shift m]
  exact (by decide +kernel : ∀ i ∈ range 48,
    3≤(details (i+5)).card ∧ (details (i+5)).card≤7) _ (mem_range.mpr (by omega))

theorem fine_card {n : ℕ} (m : 5≤k) :
    (details k).card=n ↔ (k-5)%48 ∈ fineSlots n := by
  rw [fineSlots,mem_filter,fine_shift m]
  exact (and_iff_right (mem_range.mpr (by omega))).symm

theorem six_signs (m : 5≤k) :
    (details k).card=6 ↔ k%48=3 ∨ k%48=18 := by
  rw [fine_card m,fine_frequencies.2.2.2.1,mem_insert,mem_singleton]
  omega

theorem seven_signs (h : 1≤k) : (details k).card=7 ↔ k%24=6 := by
  by_cases m : 5≤k
  · rw [fine_card m,fine_frequencies.2.2.2.2,mem_insert,mem_singleton]
    omega
  rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega with rfl|rfl|rfl|rfl <;> decide +kernel

end PointGroup

end Hex.Honey
