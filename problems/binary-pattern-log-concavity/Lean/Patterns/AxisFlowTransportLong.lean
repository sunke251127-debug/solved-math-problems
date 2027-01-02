import Patterns.AxisFlowTransportWide

/-!
# Comparing separated coefficient ratios

The second component estimate controls every target slot count.
A single monotonicity comparison replaces the two rising factors by a square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_far (hp : 1 ≤ p) (hq : q+2*i ≤ s+1) (ht : t ≤ p*i)
    (hv : t ≤ v) (u : ℕ) :
    scoreRate p s q t ≤ 4*(((v:ℝ)+1)/(t+1:ℝ))^2*scoreRate p s u v := by
  have he := (score_rate_ceiling hp hq ht).trans
    (show 4*((s:ℝ)+1)*(s+2) ≤ 4*(((v:ℝ)+1)*(v+2)*scoreRate p s u v) by
      linarith only [score_rate_floor hp s u v])
  have hx : ((v:ℝ)+2)*(t+1) ≤ ((v:ℝ)+1)*(t+2) := by
    linarith only [show (t:ℝ) ≤ v by exact_mod_cast hv]
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (t:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hx (mul_nonneg (show 0 ≤ (v:ℝ)+1 by positivity)
      (score_rate_pos hp s u v).le)]

theorem fourth_distortion (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ((1+x)^4-1)^2 ≤ 16*x^2*(1+x)^4 := by
  have hl : 0 ≤ (1+x)^4-1 := by
    ring_nf
    positivity
  have hh : (1+x)^4-1 ≤ 4*x*(1+x)^2 := by
    have he : 0 ≤ 2-x^2 := by nlinarith
    linarith only [mul_nonneg (sq_nonneg x) he]
  convert pow_le_pow_left₀ hl hh 2 using 1
  ring

end Patterns.Weighted.AxisFlow
