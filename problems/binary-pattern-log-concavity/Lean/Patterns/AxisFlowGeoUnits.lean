import Patterns.AxisFlowGeoBracket
import Patterns.DensityVariance

/-!
# A dimensionless bracket for both moments

Here g is the reciprocal width, t is the time scale
and d is the loss of mean divided by the width.
The variance is an exact quadratic in these variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

structure GeometricBand (g t d w : ℝ) : Prop where
  mesh : 0 ≤ g
  width : g ≤ 1/55
  time : 0 < t
  loss : 0 ≤ d
  lo : (1-g^2)*t ≤ (12*t^2+(1-4*g^2)/5)*d
  hi : 12*t*d ≤ 1-g^2
  nn : 0 ≤ w
  eq : w = 1/4-g^2/4-d^2-2*t*d

theorem block_units (hp : 0 < P) (hl : bigNum P T ≤ x*bigDen P T)
    (hu : x*(3*T) ≤ smallNum P T) :
    (1-(1/P)^2)*(T/(2*P)) ≤ (12*(T/(2*P))^2+(1-4*(1/P)^2)/5)*((x-T)/(2*P)) ∧
    12*(T/(2*P))*((x-T)/(2*P)) ≤ 1-(1/P)^2 := by
  unfold bigNum bigDen at hl
  unfold smallNum at hu
  constructor
  · field_simp
    linarith only [hl]
  field_simp
  linarith only [hu]

theorem geometric_band (hp : 55 ≤ p) (hq : 0 < q) (hu : q < 1) :
    GeometricBand (1/(p:ℝ)) (timeScale p q) (midLoss p q) (variance p q/(p:ℝ)^2) := by
  have hp' : 0 < p := by omega
  have hpp : 0 < (p:ℝ) := by positivity
  have he := block_bracket hq hu hp'
  have hh := block_units hpp he.1 he.2
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp),
    div_pos (zero_lt_one.trans (scale_above hq hu)) (by positivity),?_,hh.1,hh.2,
    div_nonneg (variance_nonneg hp' hq hu) (sq_nonneg _),scale_variance hp' hq hu⟩
  apply le_of_mul_le_mul_left _ hpp
  rw [midLoss_eq hp' hq hu]
  linarith only [mean_midpoint hp' hq hu]

theorem GeometricBand.coarse (h : GeometricBand g t d w) :
    9996/10000*t ≤ (12*t^2+1/5)*d ∧ 12*t*d ≤ 1 := by
  have hh := pow_le_pow_left₀ h.mesh h.width 2
  have ha : 9996/10000 ≤ 1-g^2 := by linarith only [hh]
  have he := mul_nonneg (sq_nonneg g) h.loss
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha h.time.le,h.lo,he]
  linarith only [h.hi,sq_nonneg g]

end Patterns.Weighted.AxisFlow
