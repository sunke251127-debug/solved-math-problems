import ForestPair

/-! Paying for cross-side omissions and completing the squares. -/
namespace Screening.Forest

noncomputable def error (y a c : ℝ) := |y|-2*(|a|+c)/3

theorem order_square (y a c : ℝ) :
    a*y+c*|y|-3*y^2/4 ≤ (|a|+c)^2/3-3*(error y a c)^2/4 := by
  have h := le_abs_self (a*y)
  rw [abs_mul] at h
  unfold error
  linarith only [h,sq_abs y]

theorem residual {y a c r : ℝ} (ha : 2*|a| ≤ r-1) (hc : c ≤ r-1) :
    |y| ≤ r-1+|error y a c| := by
  have e := le_abs_self (error y a c)
  unfold error at e ⊢
  linarith only [e,ha,hc]

theorem low_forces_residual {y a c r C g t b d : ℝ}
    (ha : 2*|a| ≤ r-1) (hc : c ≤ r-1) (hr : r ≤ g)
    (hd : d ≤ t-g) (hy : 2*y = 2*b-C+d) (small : b < g) :
    (C-t-3*g)/2 ≤ |error y a c| := by
  linarith only [residual (y := y) ha hc,neg_le_abs y,hd,hy,small,hr]

theorem price_extra {z g : ℝ} : g*z ≤ g^2/3+3*z^2/4 := by
  linarith only [sq_nonneg (3*z-2*g)]

theorem small_surplus {g t C z : ℝ} (hp : 0 ≤ t) (h : g ≤ t)
    (hc : 6*t ≤ C) (hz : (C-t-3*g)/2 ≤ |z|) :
    (t-g)*(C/2+(t-g)+g/3)+t^2/4 ≤ 3*z^2/4 := by
  have a := mul_self_le_mul_self (show 0 ≤ (C-t-3*g)/2 by linarith only [hp,h,hc]) hz
  have b := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 3*C+4*t-10*g by linarith only [hp,h,hc])
  linarith only [a,b,sq_abs z,sq_nonneg (49*g-23*t),sq_nonneg t]

theorem parity_reserve {t : ℝ} (h : 6 ≤ t) : t/4 < t^2/4 := by
  linarith only [mul_pos (show 0 < t by linarith) (show 0 < t-1 by linarith)]

theorem deletion_strict {t C : ℝ} (h : 6 ≤ t) (hc : 6*t ≤ C) :
    0 < C^2-(2*t+6)*C-10*t+25 := by
  have e := mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ C+4*t-6 by linarith only [h,hc])
  linarith only [e,h,sq_nonneg (t-1)]

end Screening.Forest
