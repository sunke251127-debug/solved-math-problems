import Patterns.AxisFlowTailBounded

/-!
# A lower bound on the total share at a small cutoff

At most linear growth of the scaled activity in
the actual score forces enough ordinary tiles.
The second bound absorbs the length of the arc
when the individual share has no uniform floor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_load_scalar (hr : 1000000000000000000 ≤ R) (he : 0 ≤ e)
    (ht : t ≤ 20000000*R) (hl : e ≤ 1/10^13 → 1 ≤ 5*t*e^2) :
    100000 ≤ R*e ∧ R ≤ 10^13*(R*e)^2 := by
  have hp : 0 < R := by linarith only [hr]
  rcases le_total e (1/10^13) with hh|hh
  · have ha : 1 ≤ 10^8*R*e^2 := by
      linarith only [hl hh,mul_le_mul_of_nonneg_right ht (sq_nonneg e)]
    have hb : R ≤ 10^8*(R*e)^2 := by
      linarith only [mul_le_mul_of_nonneg_left ha hp.le]
    refine ⟨?_,by linarith only [hb,sq_nonneg (R*e)]⟩
    apply le_of_sq_le_sq _ (mul_nonneg hp.le he)
    linarith only [hr,hb]
  have hs : 100000 ≤ R*e := by
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,hr]
  exact ⟨hs,by linarith only [mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hp.le he),hs]⟩

theorem tail_load (hp : 18 ≤ p) (hu : p ≤ 54) (hx : 0 < x) (hy : x < 1)
    (hz : 0 < z) (hr : 1000000000000000000 ≤ R) (ht : z/(p:ℝ)^2 ≤ 20000000*R) :
    100000 ≤ R*Density.share p x z ∧ R ≤ 10^13*(R*Density.share p x z)^2 := by
  have he := (Density.share_bounds (show 0 < p by omega) hx hy hz).1
  apply tail_load_scalar hr he.le ht
  intro hh
  have hf := far_share_floor hp hu le_rfl hx hy hz hh
  have hm : (18:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 9/10 ≤ 2*Real.sqrt (z/(p:ℝ)^2)*Density.share p x z := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by positivity)
    linarith only [hm,hf]
  have hs := pow_le_pow_left₀ (by norm_num) hl 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
  linarith only [hs]

end Patterns.Weighted.AxisFlow
