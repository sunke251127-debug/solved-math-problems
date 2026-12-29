import Patterns.AxisFlowDoubleClosed

/-!
# Discarding the small root after fifty thousand sites

Bernoulli's inequality gives one factor two every
1100 sites. Thirty such factors suffice throughout
the indicated range of activities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_amplify (hx : 1+1/1100 ≤ x) (hn : 50000 ≤ n) :
    1000000000 ≤ x^n := by
  have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1100) 1100
  have hd : (2:ℝ) ≤ 1+(↑(1100:ℕ):ℝ)*(1/1100) := by norm_num
  have hv : 2 ≤ x^1100 := (hd.trans hh).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  have hs : (1000000000:ℝ) ≤ 2^30 := by norm_num
  apply (hs.trans (pow_le_pow_left₀ (by norm_num) hv 30)).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hx]) (by omega)

theorem DoubleRoot.correction (h : DoubleRoot z t e) (hn : 50000 ≤ n) :
    1000000000*|1-t|^n ≤ t^n := by
  have hd : (1+1/1100)*|1-t| ≤ t := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.lower)]
    linarith only [h.upper]
  apply (mul_le_mul_of_nonneg_right
    (double_amplify (x:=1+1/1100) le_rfl hn) (pow_nonneg (abs_nonneg (1-t)) n)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hd _

theorem DoubleRoot.zero_bounds (h : DoubleRoot z t e) (hr : 50000 ≤ r) :
    (1-1/1000000000)*doubleScale t e r ≤ pol z r ∧
    pol z r ≤ (1+1/1000000000)*doubleScale t e r := by
  have hh := mul_le_mul_of_nonneg_left
    (h.correction (show 50000 ≤ r+1 by omega)) h.pos.le
  have he : |e*(1-t)^(r+1)| ≤ doubleScale t e r/1000000000 := by
    rw [abs_mul,abs_of_pos h.pos,abs_pow,doubleScale]
    linarith only [hh]
  rw [h.closed]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

end Patterns.Weighted.AxisFlow
