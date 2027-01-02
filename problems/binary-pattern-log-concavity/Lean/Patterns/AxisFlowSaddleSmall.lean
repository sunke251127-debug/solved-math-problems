import Patterns.AxisFlowSaddlePenalty

/-!
# Control at a hypothetical small radius

The square of the unused powers contains at
least p factors. A tenth power in the score pays
for the activity, the constants and one remaining
copy of the score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem unused_power (hj : 6*j ≤ p) (hx : 0 < x) (hu : x < 1)
    (h : w^10*x^p ≤ 1) : w^5*x^(p-3*j) ≤ 1 := by
  have he : (w^5*x^(p-3*j))^2 ≤ 1 := by
    rw [mul_pow,← pow_mul,← pow_mul]
    apply le_trans _ h
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hu.le (by omega : p ≤ (p-3*j)*2))
      (by rw [pow_mul]; exact sq_nonneg _)
  linarith only [he,sq_nonneg (w^5*x^(p-3*j)-1)]

theorem small_share (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hw : 280 ≤ w) (hl : z/(p:ℝ)^2 ≤ 85*w^2) (h : w^10*x^p ≤ 1) :
    (1-Density.share p x z)*p*(1-x)*w ≤ 2 := by
  have ht : 0 < w := by linarith only [hw]
  have he := unused_power (by omega : 6*(p/6) ≤ p) hx hu h
  have hb := saddle_penalty hp (rfl : p/6 = p/6) hx hu hz hl
  have ha := mul_le_mul_of_nonneg_right hb ht.le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  linarith only [he,mul_le_mul_of_nonneg_right ha (sq_nonneg w),
    mul_self_le_mul_self (by norm_num) hw]

theorem small_speed (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hw : 280 ≤ w) (hl : z/(p:ℝ)^2 ≤ 85*w^2) (h : w^10*x^p ≤ 1) :
    (AxisPressure.speed p z x*(1-x)-2)*w ≤ 1 := by
  have hn : 0 < p := by omega
  have he := (Density.share_bounds hn hx hu hz).2
  have hm := mul_le_mul_of_nonneg_right he.le (Density.mean_nonneg hn hx hu)
  have hg : (2+2*Density.geom x)*(1-x) = 2 := by
    rw [Density.geom,add_mul,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
    ring
  have ht : AxisPressure.speed p z x ≤ 2+2*Density.geom x+(1-Density.share p x z)*p/2 := by
    unfold AxisPressure.speed Density.slope Density.cost
    linarith only [he,hm,Density.mean_le_geom hn hx hu]
  have hw' : 0 < w := by linarith only [hw]
  linarith only [small_share hp hx hu hz hw hl h,
    mul_le_mul_of_nonneg_right ht (mul_nonneg (sub_pos.mpr hu).le hw'.le),
    congrArg (fun y => y*w) hg]

end Patterns.Weighted.AxisFlow
