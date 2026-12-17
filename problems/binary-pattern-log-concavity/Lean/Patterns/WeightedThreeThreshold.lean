import Patterns.WeightedThreeFirst
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring

/-! The first negative minor needs a single test at an explicitly rounded
length, even for hit weights arbitrarily close to one half. -/

noncomputable section
namespace Patterns.Weighted.Family

def lengthScale (z : ℝ) := 2+3/(z-1/2)

/-- This choice is used for 1/2 < z ≤ 1. Equality means move one step on. -/
def firstViolation (z : ℝ) : ℕ :=
  let j := ⌊lengthScale z⌋₊+1
  if criticalWeight j < z then j else j+1

private theorem scale_anti {x y : ℝ} (hx : 1/2 < x) (hy : 1/2 < y) :
    lengthScale x < lengthScale y ↔ y < x := by
  rw [lengthScale, lengthScale, add_lt_add_iff_left,
    div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith

theorem criticalWeight_window (n : ℕ) (hn : 4 ≤ n) :
    1/2 < criticalWeight n ∧
    lengthScale (criticalWeight n) = (n:ℝ) - 2/((n:ℝ)^2-2*n-1) ∧
    (n:ℝ)-1 < lengthScale (criticalWeight n) ∧
    lengthScale (criticalWeight n) < (n:ℝ) := by
  have hr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0:ℝ) < n := by linarith
  have h₂ : (0:ℝ) < n-1 := by linarith
  have h₃ : (0:ℝ) < n-3 := by linarith
  have h₄ : (2:ℝ) < (n:ℝ)^2-2*n-1 := by nlinarith
  have h₅ : (0:ℝ) < (n:ℝ)^2-2*n-1 := by linarith
  have h : lengthScale (criticalWeight n) = (n:ℝ) - 2/((n:ℝ)^2-2*n-1) := by
    rw [lengthScale, criticalWeight, add_sub_cancel_left]
    rw [div_div_eq_mul_div,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
    apply mul_right_cancel₀ h₅.ne'
    rw [add_mul,sub_mul,div_mul_cancel₀ _ h₅.ne',div_mul_cancel₀ _ h₅.ne']
    ring
  refine ⟨?_,h,?_,?_⟩
  · rw [criticalWeight]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [h]
    linarith only [(div_lt_one h₅).mpr h₄]
  · rw [h]
    exact sub_lt_self _ (by positivity)

theorem criticalWeight_strict (n m : ℕ) (hn : 4 ≤ n) (hm : n < m) :
    criticalWeight m < criticalWeight n := by
  obtain ⟨hn',_,_,hnU⟩ := criticalWeight_window n hn
  obtain ⟨hm',_,hmL,_⟩ := criticalWeight_window m (by omega)
  have h : (n:ℝ)+1 ≤ m := by exact_mod_cast hm
  exact (scale_anti hn' hm').mp (by linarith)

theorem firstViolation_iff (z : ℝ) (hz : 1/2 < z)
    (n : ℕ) (hn : 4 ≤ n) : criticalWeight n < z ↔ firstViolation z ≤ n := by
  have hx : 0 ≤ lengthScale z := by
    have h := sub_pos.mpr hz
    unfold lengthScale
    positivity
  let j := ⌊lengthScale z⌋₊+1
  have hL : (j:ℝ)-1 ≤ lengthScale z := by
    simpa [j] using Nat.floor_le hx
  have hU : lengthScale z < (j:ℝ) := by
    simpa [j] using Nat.lt_floor_add_one (lengthScale z)
  obtain ⟨hn',_,hl,hu⟩ := criticalWeight_window n hn
  change criticalWeight n < z ↔ (if criticalWeight j < z then j else j+1) ≤ n
  rcases lt_trichotomy n j with h|h|h
  · have h' : (n:ℝ)+1 ≤ j := by exact_mod_cast h
    rw [← scale_anti hz hn']
    have : ¬ lengthScale z < lengthScale (criticalWeight n) := by linarith
    exact iff_of_false this (by split <;> omega)
  · rw [h]
    split <;> simp_all
  · have h' : (j:ℝ)+1 ≤ n := by exact_mod_cast h
    rw [← scale_anti hz hn']
    have : lengthScale z < lengthScale (criticalWeight n) := by linarith
    exact iff_of_true this (by split <;> omega)

theorem firstViolation_bounds (z : ℝ) (hz : 1/2 < z) (hz' : z ≤ 1) :
    9 ≤ firstViolation z ∧
    (firstViolation z = ⌊lengthScale z⌋₊+1 ∨ firstViolation z = ⌊lengthScale z⌋₊+2) := by
  have hx : 8 ≤ lengthScale z := by
    have hv : 6 ≤ 3/(z-1/2) := (le_div_iff₀ (sub_pos.mpr hz)).mpr (by linarith)
    unfold lengthScale
    linarith
  have hh : 8 ≤ ⌊lengthScale z⌋₊ := by
    exact Nat.le_floor (by simpa using hx)
  unfold firstViolation
  dsimp only
  split <;> omega

variable (w : Family)

theorem weighted_three_first_violation (hp : w.a+w.b=1)
    (hb : w.base=true) (hs : w.start=true) (hz : 1/2 < w.z)
    (n : ℕ) (hn : 1 ≤ n) :
    w.firstMinor n < 0 ↔ firstViolation w.z ≤ n := by
  by_cases h : 4 ≤ n
  · rw [(w.weighted_three_first_sign hp hb hs n h).2.2, firstViolation_iff _ hz n h]
  · have ht := (firstViolation_bounds _ hz w.hz').1
    have : ¬ firstViolation w.z ≤ n := by omega
    obtain ⟨h₀,h₁,h₂⟩ := w.weighted_three_first_counts hp hb hs n hn
    rw [firstMinor,h₀,h₁,h₂]
    exact iff_of_false (by
      rw [Nat.choose_eq_zero_of_lt (by omega : n-2 < 3),
          Nat.choose_eq_zero_of_lt (by omega : n-1 < 3)]
      simp) this

theorem weighted_three_unit_transition (hp : w.a+w.b=1)
    (hb : w.base=true) (hs : w.start=true) (hz : w.z=1)
    (n : ℕ) (hn : 1 ≤ n) : w.firstMinor n < 0 ↔ 9 ≤ n := by
  rw [w.weighted_three_first_violation hp hb hs (by rw [hz]; norm_num) n hn, hz]
  norm_num [firstViolation,lengthScale,criticalWeight]

end Patterns.Weighted.Family
