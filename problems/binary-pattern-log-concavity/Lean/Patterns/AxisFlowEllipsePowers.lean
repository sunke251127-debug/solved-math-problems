import Patterns.AxisFlowEllipseWindow

/-!
# An increasing sequence of reciprocal power bounds

Bernoulli's inequality compares consecutive slot counts.
A fixed loss of slots is allowed, so the estimate also
applies to the two neighbors of the central score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem ellipse_bernoulli (hy : 1 ≤ y) (hx : y ≤ x)
    (hh : (n:ℝ)*(x-y)=y-1) (hi : i ≤ n) :
    x^i ≤ y^(i+1) := by
  have hp := zero_lt_one.trans_le hy
  have hq := hp.trans_le hx
  have hd : -2 ≤ y/x-1 := by linarith only [div_pos hp hq]
  have hr := one_add_mul_le_pow hd i
  rw [show 1+(y/x-1)=y/x by ring] at hr
  have hu : (1+(i:ℝ)*(y/x-1))*y ≥ 1 := by
    apply le_of_mul_le_mul_right _ hq
    have ht : (i:ℝ)*(x-y) ≤ y-1 := by
      rw [← hh]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (sub_nonneg.mpr hx)
    rw [mul_right_comm (1+(i:ℝ)*(y/x-1)) y x, add_mul, mul_assoc (i:ℝ), sub_mul, div_mul_cancel₀ _ hq.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right ht hp.le]
  have ha := hu.trans (mul_le_mul_of_nonneg_right hr hp.le)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hq i),one_mul,← pow_succ] at ha
  exact ha

theorem ellipse_power_step (hv : 0 ≤ v) (hn : 0 < n) (ha : a ≤ n) :
    (1+v/(n:ℝ))^(n-a) ≤ (1+v/((n:ℝ)+1))^(n+1-a) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [show n+1-a=n-a+1 by omega]
  apply ellipse_bernoulli (n:=n) _ _ _ (Nat.sub_le n a)
  · exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left hv hp (by linarith))
  field_simp <;> ring

theorem ellipse_power_lower (hv : 0 ≤ v) (hn : 0 < n) (ha : a ≤ n) (hr : n ≤ r) :
    (1+v/(n:ℝ))^(n-a) ≤ (1+v/(r:ℝ))^(r-a) := by
  induction r,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    rw [Nat.cast_add_one]
    exact ih.trans (ellipse_power_step hv (hn.trans_le hr) (ha.trans hr))

end Patterns.Weighted.AxisFlow
