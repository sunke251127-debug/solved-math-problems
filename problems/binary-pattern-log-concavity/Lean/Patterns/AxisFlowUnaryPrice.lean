import Patterns.AxisFlowUnaryChoose

/-!
# A uniform geometric ratio at width one

At most 6006 singles remain. The large factors
in the denominator count available positions and
one more than the number of dimers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_price (hk : 1000000000000000000 ≤ v) (hz : 0 ≤ z) (ht : z ≤ 1187800)
    (hw : 0 ≤ w) (hd : w ≤ v+7000) (ha : v ≤ 2*A+6008) (hb : v ≤ 2*B+6008)
    (hx : 0 ≤ x) (hu : x ≤ 6006) (hy : 0 ≤ y) (hy' : y ≤ 6006) :
    5500*z*x*y*w ≤ A*B := by
  have hv : 0 ≤ v := by linarith only [hk]
  have hl : 499/1000*v ≤ A := by linarith only [hk,ha]
  have hr : 499/1000*v ≤ B := by linarith only [hk,hb]
  have hh : w ≤ 1001/1000*v := by linarith only [hk,hd]
  have hm := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 5500)) hu hx (by norm_num)) hy' hy (by norm_num))
    hh hw (by norm_num)
  have hn := mul_le_mul hl hr (by positivity) (by linarith only [hl,hv])
  linarith only [hm,hn,mul_le_mul_of_nonneg_right hk hv,hv]

theorem unary_price_nat (hk : 1000000000000000000 ≤ k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hs : s ≤ k+2) (hr : k-2 ≤ r)
    (hi : 2*(i+1) ≤ r) (hj : r ≤ 2*i+6006) (hl : l ≤ 6006) :
    5500*z*((r-2*i:ℕ):ℝ)*((r-2*i-1:ℕ):ℝ)*((s:ℝ)+l+1) ≤
      ((r-i:ℕ):ℝ)*((i:ℝ)+1) := by
  apply unary_price (by exact_mod_cast hk : (1000000000000000000:ℝ) ≤ k)
    hz ht (by positivity) _ _ _ (by positivity) _ (by positivity)
  all_goals norm_cast <;> omega

end Patterns.Weighted.AxisFlow
