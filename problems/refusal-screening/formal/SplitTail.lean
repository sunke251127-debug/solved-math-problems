import SplitPrices

/-! Uniform bounds on the two endpoint terms for large t.
All the arithmetic (including the strict rounding margins) is rational. -/
namespace Screening.Split
variable {t l r d p : ℚ}

theorem chord (hl : 0 ≤ l) (lo : l ≤ r) (hi : r ≤ p) (deg : p+1-r ≤ d) :
    r/d ≤ l/(p+1-l)+(r-l)*(p+1)/(p+1-l) := by
  have h₁ : 0 < p+1-r := by linarith
  have h₂ : 0 < p+1-l := by linarith
  have rp : 0 ≤ r := by linarith
  refine (div_le_div_of_nonneg_left rp h₁ deg).trans ?_
  rw [← add_div, div_le_div_iff₀ h₁ h₂]
  have h := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  nlinarith [mul_nonneg (show 0 ≤ p by linarith) h]

theorem early_exterior (ht : 80 ≤ t) (hl : 0 ≤ l) (small : l ≤ t/3)
    (lo : l ≤ r) (hi : r ≤ t-1) (deg : t-r ≤ d) :
    r/d ≤ l/(2*t/3)+(3/2)*(r-l) := by
  have hc := chord hl lo hi (d:=d) (by linarith)
  refine hc.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_left hl (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith : 0 < t-1+1-l)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show t-1+1 ≤ 3/2*(t-1+1-l) by linarith) (sub_nonneg.mpr lo)]

theorem early_room (ht : 80 ≤ t) :
    3/(2*t*(2*t/3)) < 1/(12*(t+1)) := by
  have h : 0 < t := by linarith
  have i : 0 < 2*t/3 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith [sq_nonneg (t-80)]

theorem lower_bonus {b : ℚ} (ht : 80 ≤ t) (hb : 1 ≤ b) (hl : 1 ≤ l) :
    1/(t+1) ≤ bonus (t+b-1) b (l-1) := by
  unfold bonus
  have ht' : 0 < t := by linarith
  have hb' : 0 < b := by linarith
  have hl' : 0 ≤ l-1 := by linarith
  have h : 0 < t+b-1+b := by linarith
  refine le_add_of_le_of_nonneg ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) h]
    nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ b-1 by linarith)]
  · rw [sub_add_cancel]
    positivity

theorem mid_bonus {b : ℚ} (ht : 80 ≤ t) (hb : 1 ≤ b) (late : t/3 < l) :
    1/10 ≤ bonus (t+b-1) b (l-1) := by
  unfold bonus
  rw [sub_add_cancel]
  have tp : 0 < t := by linarith
  have bp : 0 < b := by linarith
  have kp : 0 < l-1 := by linarith
  have hp : 0 < t+b-1+b := by linarith
  by_cases large : t/8 ≤ b
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ hp]
    linarith
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have bound : t+b ≤ 71/20*(l-1) := by linarith
  have h := mul_le_mul bound (show t+b+2*(l-1) ≤ (71/20+2)*(l-1) by linarith)
    (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (t+b)*(t+b+2*(l-1)))]
  nlinarith [sq_nonneg (l-1)]

theorem late_bonus {b : ℚ} (ht : 80 ≤ t) (hb : 1 ≤ b) (late : t/2 < l) :
    1/6 ≤ bonus (t+b-1) b (l-1) := by
  unfold bonus
  rw [sub_add_cancel]
  have tp : 0 < t := by linarith
  have bp : 0 < b := by linarith
  have kp : 0 < l-1 := by linarith
  have hp : 0 < t+b-1+b := by linarith
  by_cases large : t/4 ≤ b
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ hp]
    linarith
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have bound : t+b ≤ 13/5*(l-1) := by linarith
  have h := mul_le_mul bound (show t+b+2*(l-1) ≤ (13/5+2)*(l-1) by linarith)
    (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (t+b)*(t+b+2*(l-1)))]
  nlinarith [sq_nonneg (l-1)]

theorem relative_primary {Z H n N c e : ℚ} (n₀ : 0 < n) (h₀ : 0 < H)
    (n₁ : n ≤ c*N) (h₁ : H ≤ e*N) (z : N^2/4 < Z)
    (hc : 0 < c) (he : 0 < e) :
    1/(4*e*c) < Z/(H*n) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have q := mul_le_mul h₁ n₁ n₀.le (h₀.le.trans h₁)
  nlinarith [mul_lt_mul_of_pos_left z (show 0 < e*c by positivity)]

theorem basic_ratio {Z H n N : ℚ} (n₀ : 0 < n) (h₀ : 0 < H)
    (n₁ : n ≤ 3*N/2) (h₁ : H ≤ 2*N) (z : N^2/4 < Z) :
    1/12 < Z/(H*n) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h₁ n₁ n₀.le (by linarith)]

theorem event_ratio {Z H n N c e : ℚ} (n₀ : 0 < n) (h₀ : 0 < H)
    (n₁ : n ≤ c*N) (h₁ : H ≤ e*N) (z : N^2/4 < Z)
    (hc : 0 < c) (he : 0 < e) :
    1/(8*e*c) < Z/(2*H*n) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have q := mul_le_mul h₁ n₁ n₀.le (h₀.le.trans h₁)
  nlinarith [mul_lt_mul_of_pos_left z (show 0 < e*c by positivity)]

end Screening.Split
