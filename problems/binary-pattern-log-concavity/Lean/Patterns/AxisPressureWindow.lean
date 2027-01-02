import Patterns.AxisPressureMonomial

/-!
# Two scales for the loss on a bounded interval

The first comparison keeps a single score factor and
controls values. The second keeps two and will control
the logarithmic derivative at the left endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch

variable {a t : ℝ} {j : ℕ}

theorem square_tail (ha : 22 ≤ a) (ha' : a ≤ 27) (hj : 279 ≤ j)
    (ho : j%2=1) : ((j:ℝ)+1)^2 * loss j (a*(a+1)) ≤
      41/10 * 280^2 * ratioRoot a ^ 280 := by
  have h₀ : 0 < a := by linarith
  have he : 4+1/(a*(a+1)) ≤ 41/10 * (1-1/1000)^2 := by
    field_simp
    nlinarith only [ha,sq_nonneg (a-22)]
  have hl := trial_loss_le h₀ ho (root_small h₀ ha' hj) (by norm_num) he
  have hm := monomial_le (ratio_range h₀).1.le (root_ceiling h₀ ha') (by omega : 280 ≤ j+1)
  rw [Nat.cast_succ] at hm
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ((j:ℝ)+1)),hm]

theorem linear_tail (ha : 22 ≤ a) (ha' : a ≤ 27) (hj : 279 ≤ j)
    (ho : j%2=1) : ((j:ℝ)+1) * loss j (a*(a+1)) ≤
      41/10 * 280 * ratioRoot a ^ 280 := by
  have hm : (280:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show 280 ≤ j+1 by omega)
  have h₀ : 0 < a := by linarith
  have hq : 0 ≤ ((j:ℝ)+1)*loss j (a*(a+1)) := by unfold loss; positivity
  linarith only [square_tail ha ha' hj ho,mul_le_mul_of_nonneg_right hm hq]

theorem at_most (ha : 22 ≤ a) (ha' : a ≤ 27) (hj : 279 ≤ j)
    (ho : j%2=1) (ht : 0 ≤ t) (hu : t ≤ a*(a+1)) :
    ((j:ℝ)+1) * loss j t ≤ 41/10 * 280 * ratioRoot a ^ 280 := by
  apply le_trans _ (linear_tail ha ha' hj ho)
  rcases hu.eq_or_lt with he|he
  · rw [he]
  exact mul_le_mul_of_nonneg_left (loss_strict j (by omega) ht he).le (by positivity)

end Patterns.Weighted.AxisPressure
