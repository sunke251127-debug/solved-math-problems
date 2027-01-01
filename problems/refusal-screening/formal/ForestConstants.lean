import ForestPair

/-! The linear allowance per component and the comparison with the best split. -/
namespace Screening.Forest

noncomputable def excess (t r : ℝ) := 11*r^2/36+(t-r)*r/8-13*t^2/72

theorem small_component {t r : ℝ} (tr : 0 < t) (rp : 0 ≤ r) (h : 2*r ≤ t) :
    excess t r - 3*t/4 < 0 := by
  unfold excess
  linarith only [tr,sq_nonneg t,mul_le_mul_of_nonneg_left h rp,
    mul_le_mul_of_nonneg_left h tr.le]

theorem split_product {t r g : ℝ} (h : t ≤ 2*r) (u : r ≤ g) :
    g*(t-g) ≤ r*(t-r) := by
  linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ r+g-t by linarith only [h,u])]

theorem cubic_gap {t r : ℝ} (h : r ≤ t) :
    r*excess t r/2 ≤ t*(r-t/2)^2/4 := by
  have a : 0 ≤ 13*r^2-14*r*t+9*t^2 := by
    linarith only [sq_nonneg (13*r-7*t),sq_nonneg t]
  unfold excess
  linarith only [mul_nonneg (sub_nonneg.mpr h) a]

theorem last_gap {t r : ℝ} (h : 6 ≤ t) (lo : t ≤ 2*r) (hi : r ≤ t) :
    (r-t/2)^2+t/4 < 3*r*t/8 := by
  have a := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have c := mul_le_mul_of_nonneg_left hi (show 0 ≤ t by linarith)
  have b := mul_le_mul_of_nonneg_left h (show 0 ≤ t by linarith)
  linarith only [h,a,b,c]

theorem strict_comparison {t g r : ℝ} (h : 6 ≤ t) (lo : t ≤ 2*r) (u : r ≤ g)
    (hi : g ≤ t) (pos : 0 ≤ excess t r-3*t/4) :
    (t-4)*g*(t-g)/4+(r-1)*(excess t r-3*t/4)/2 < (t-4)*t^2/16-t/4 := by
  have a := mul_le_mul_of_nonneg_left (split_product lo u) (show 0 ≤ t-4 by linarith)
  linarith only [a,cubic_gap (u.trans hi),last_gap h lo (u.trans hi),pos]

theorem linear_allowance {t g L r : ℝ} (rp : 2 ≤ r) (rg : r ≤ g)
    (sum : t = g+L) :
    r/18+L/4+L+2*g+4*(r-1)/3+3*L+1 ≤ 17*t/4 := by
  linarith only [rp,rg,sum]

theorem side_subtotal {t g L r C : ℝ} (rp : 2 ≤ r) (rg : r ≤ g)
    (sum : t = g+L) (lp : 0 ≤ L) (hc : 13*t^2/72+5*t ≤ C) :
    r^2*(r-1)/8+L*r^2/16+r*(r^2-1)/36+2*(r-1)^2/3
      +3*L*(r-1)/2+r/4-(r-1)*((C-L)/2-g) ≤ (r-1)*(excess t r-3*t/4)/2 := by
  have lb : 0 ≤ r-1 := by linarith only [rp]
  have c := mul_le_mul_of_nonneg_left hc lb
  have d := mul_le_mul_of_nonneg_left (linear_allowance rp rg sum) lb
  have j := mul_le_mul_of_nonneg_left (show L ≤ t-r by linarith only [sum,rg])
    (mul_nonneg lb (show 0 ≤ r by linarith only [rp]))
  unfold excess
  linarith only [rp,c,d,j,mul_le_mul_of_nonneg_left rp lp]

theorem cost_share {t g L r : ℝ} (rp : 2 ≤ r) (rg : r ≤ g)
    (sum : t = g+L) (lp : 0 ≤ L) :
    6*L*r*(2*r+L)/16 ≤ t*(3*L*(r-1)/2) := by
  have e : 0 ≤ r := by linarith only [rp]
  have j := mul_le_mul_of_nonneg_left (show 2*r+L ≤ 2*t by linarith only [sum,rg,lp])
    (mul_nonneg lp e)
  have k := mul_le_mul_of_nonneg_left rp (mul_nonneg lp
    (show 0 ≤ t by linarith only [rp,rg,lp,sum]))
  linarith only [j,k]

end Screening.Forest
