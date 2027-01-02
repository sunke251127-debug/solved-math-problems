import Patterns.AxisPressureOffsetStrip

/-!
# The side of the gap determines the size of the drop

The same strict inequalities apply to every starting
parameter at sufficiently high cutoffs. Below the gap the
bound on the activity uses the actual pattern length,
while the drop continues to use the original reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis

variable {P K : ℕ} {z : ℝ}

theorem late_drop (hp : 1 ≤ P) (hk : 278 ≤ K)
    (hl : 756*((max P 55:ℕ):ℝ)^2 ≤ z) (hv : z ∈ valid P K) :
    1/4 < drop P (firstOddAtLeast K) z := by
  let p := max P 55
  have hp' : P ≤ p := le_max_left _ _
  have hx : 55 ≤ p := le_max_right _ _
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have ht : 756 ≤ z/(P:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg P)
      (by exact_mod_cast hp' : (P:ℝ) ≤ p) 2) (by norm_num : (0:ℝ) ≤ 756)).trans hl
  by_contra! hd
  have hh : 944/1000 ≤ reference P K z :=
    le_min (le_trans (by norm_num) (scale_floor hk)) (at_fourth hk ht hd)
  obtain ⟨_,hu,he⟩ := fourth_trial.profile_bound hx hl
  exact he.not_ge (hh.trans (valid_profile hp hz hv hp' hu))

theorem front_drop (hp : 1 ≤ P) (hh : High P K) (hz : 0 < z)
    (hl : z ≤ 506*((max P 55:ℕ):ℝ)^2) :
    drop P (firstOddAtLeast K) z < 3/100 := by
  rcases le_or_gt 55 P with hu|hu
  · rw [max_eq_left hu] at hl
    exact early_drop hp hh.1 hz ((div_le_iff₀ (by positivity)).mpr hl)
  rw [max_eq_right hu.le,Nat.cast_ofNat] at hl
  have ht := offset_drop hp hu.le hh.1 (hh.2.resolve_left hu.not_ge) hz (by linarith)
  exact ht.1.trans (by norm_num)

theorem high_separation (hp : 1 ≤ P) (hh : High P K) (hz : 0 < z)
    (hv : z ∈ valid P K) :
    (z < 506*((max P 55:ℕ):ℝ)^2 ∧ drop P (firstOddAtLeast K) z < 3/100) ∨
    (756*((max P 55:ℕ):ℝ)^2 < z ∧ 1/4 < drop P (firstOddAtLeast K) z) := by
  rcases outside_strip hp hh hv with he|he
  · exact .inl ⟨he,front_drop hp hh hz he.le⟩
  exact .inr ⟨he,late_drop hp hh.1 he.le hv⟩

end Patterns.Weighted.AxisPressure
