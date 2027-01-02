import Patterns.AxisPressurePowerFloor
import Patterns.FiniteAxisOrder

/-!
# A negative reference at the upper end of the short-word slope test

A trial argument just below k²/36 gives a lower bound on
the odd-column loss. Only integer powers and rational
comparisons are used. The actual score may be larger than
the cutoff and the actual pattern may be longer.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis Low Switch

variable {p P k K j : ℕ} {a z x : ℝ}

theorem trial_loss_lower (ha : 0 < a) (ho : j%2=1) :
    4*ratioRoot a^(j+1) ≤ loss j (a*(a+1)) := by
  have hh := ratio_range ha
  have ht : 0 ≤ loss j (a*(a+1)) := by unfold loss; positivity
  have hv := pow_le_one₀ hh.1.le hh.2.le (n:=j+1)
  have hs : (1-ratioRoot a^(j+1))^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hv)
      (sub_le_self 1 (pow_nonneg hh.1.le (j+1))) 2
  have he := mul_le_mul_of_nonneg_left hs ht
  rw [trial_loss_eq ha ho,mul_one] at he
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(a*(a+1))))
    (pow_nonneg hh.1.le (j+1))).trans he

theorem trial_large (h : 124 ≤ k) (hj : j ≤ k+1) (ho : j%2=1) :
    1/120 < loss j (((k:ℝ)-3)/6*(((k:ℝ)-3)/6+1)) := by
  let a := ((k:ℝ)-3)/6
  have hh : (124:ℝ) ≤ k := by exact_mod_cast h
  have ha : 0 < a := by unfold a; linarith
  have he : ratioRoot a = 1-6/((k+3:ℕ):ℝ) := by
    rw [ratioRoot,div_eq_iff (by positivity)]
    push_cast
    rw [sub_mul,one_mul,show a+1=((k:ℝ)+3)/6 by unfold a; ring,
      ← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
    unfold a
    ring
  have hq := ratio_range ha
  have hi : 1/480 < ratioRoot a^(k+3) := by
    rw [he]
    exact six_power (by omega)
  have hl := hi.trans_le (pow_le_pow_of_le_one hq.1.le hq.2.le (by omega : j+1 ≤ k+3))
  apply lt_of_lt_of_le _ (trial_loss_lower ha ho)
  linarith only [hl]

theorem negative_odd (h : 124 ≤ k) (hk : k ≤ j) (hj : j ≤ k+1) (ho : j%2=1)
    (hx : (k:ℝ)^2/36 ≤ x) : oddGap j x < 0 := by
  have hh : (124:ℝ) ≤ k := by exact_mod_cast h
  have ha : 0 < ((k:ℝ)-3)/6 := by linarith
  have hu : ((k:ℝ)-3)/6*(((k:ℝ)-3)/6+1) < x := by linarith only [hx]
  apply lt_trans (oddGap_strict (show 1 ≤ j by omega) (by positivity) hu)
  rw [oddGap]
  apply mul_neg_of_pos_of_neg (by unfold scale; positivity)
  have he : (124:ℝ) ≤ j := by exact_mod_cast h.trans hk
  have ht := trial_large h hj ho
  linarith only [he,mul_lt_mul_of_pos_left ht (show 0 < (j:ℝ)+1 by positivity)]

theorem negative_reference (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ p) (hr : K ≤ k)
    (h : 124 ≤ k) (hz : 0 ≤ z) (hx : (k:ℝ)^2/36 ≤ z/(p:ℝ)^2) :
    reference P K z < 0 := by
  have ho := firstOddAtLeast_odd k
  exact lt_of_le_of_lt (FiniteAxis.le_odd hp hk hz hl (hr.trans (le_firstOddAtLeast k)) ho)
    (negative_odd h (le_firstOddAtLeast k) (odd_le_succ k) ho hx)

end Patterns.Weighted.AxisPressure
