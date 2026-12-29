import Patterns.AxisFlowTailLoad

/-!
# Summing the secondary-root contribution

The number of slots is bounded by a quadratic
in the total share. Four logarithms suffice to
control the additional power in the error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_cost (hr : 0 ≤ R) (hs : 100000 ≤ R*e) (ht : R ≤ 10^13*(R*e)^2) :
    48*R^2*farDecay (R*e) ≤ 1/10^12 := by
  have hh : (R*e)^4*farDecay (R*e) ≤ 1/10^140 := by
    have hp : 0 < R*e := by linarith only [hs]
    apply le_trans _ far_exp
    rw [farDecay,← Real.exp_log (by positivity : 0 < (R*e)^4),← Real.exp_add,Real.exp_le_exp,
      Real.log_pow,Nat.cast_ofNat]
    linarith only [hs,far_log hs]
  have hp : 0 ≤ farDecay (R*e) := (Real.exp_pos _).le
  linarith only [hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr ht 2) hp]

theorem tail_small_spread (hp : 18 ≤ p) (hu : p ≤ 54) (hx : 0 < x) (hy : x < 1)
    (hz : 0 < z) (ht : z ≤ 60000000000*R) (hr : 3000000000000 < R*x)
    (hs : x ≤ 1/1000000000) :
    Density.spread p x (Density.share p x z) ≤ 100*(R*x)*x := by
  have hh : 0 < p := by omega
  have hv : 0 < R := by linarith only [hz,ht]
  obtain ⟨he,hf⟩ := Density.share_bounds hh hx hy hz
  have hm := mul_le_mul ht (pow_le_pow_of_le_one hx.le hy.le (show 4 ≤ p-2 by omega))
    (by positivity) (by positivity)
  have ha : 1-Density.share p x z ≤ (R*x)*x/1000000 := by
    linarith only [power_share (by omega : 2 ≤ p) hx hy hz,hm,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hs 2)
        (show 0 ≤ R*x^2 by positivity),show 0 ≤ R*x^2 by positivity]
  have hb : Density.share p x z*(1-Density.share p x z^2) ≤ (R*x)*x/500000 := by
    linarith only [ha,sq_nonneg (1-Density.share p x z),
      mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ he.le hf.le)) hf.le]
  have hd := pow_le_pow_left₀ (abs_nonneg _) (broad_loss hh hx hy hu) 2
  rw [sq_abs,Nat.cast_ofNat] at hd
  have hg := angle_spread hh hx hy hz
  rw [angleExtra] at hg
  linarith only [hg,mul_le_mul hb hd (sq_nonneg _) (by positivity),
    (angle_geo_range hx (by linarith only [hs])).2.1,hx,mul_le_mul_of_nonneg_right hr.le hx.le]

end Patterns.Weighted.AxisFlow
