import Patterns.AxisFlowBroadKernel

/-!
# Multiplying two complex approximations

For real targets the linear terms use the sharper
real remainders. Norms are required only for the
product of errors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_compose (ha : ‖X-(a:ℂ)‖ ≤ x) (hb : |(X-(a:ℂ)).re| ≤ y)
    (hc : ‖Y-(b:ℂ)‖ ≤ v) (hd : |(Y-(b:ℂ)).re| ≤ w) (he : |a| ≤ g) (hf : |b| ≤ l) :
    |(X*Y).re-a*b| ≤ y*l+g*w+x*v := by
  have hh : X*Y-↑(a*b:ℝ) =
      (X-(a:ℂ))*(b:ℂ)+(a:ℂ)*(Y-(b:ℂ))+(X-(a:ℂ))*(Y-(b:ℂ)) := by
    push_cast
    ring
  rw [show (X*Y).re-a*b=(X*Y-↑(a*b:ℝ)).re by rw [Complex.sub_re,Complex.ofReal_re],
    hh,Complex.add_re,Complex.add_re,broad_mul_re,Complex.re_ofReal_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (Complex.abs_re_le_norm _)).trans
  rw [abs_mul,abs_mul,norm_mul]
  exact add_le_add (add_le_add
    (mul_le_mul hb hf (abs_nonneg _) ((abs_nonneg _).trans hb))
    (mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he)))
    (mul_le_mul ha hc (norm_nonneg _) ((norm_nonneg _).trans ha))

def broadPolynomial (u : ℝ) := 91+143*u^2+50*u^4+5*u^6
def broadError (u : ℝ) := broadPolynomial u*u^2*bellWeight u
def broadModel (H b u : ℝ) := bellModel u*(H*u^2-(b+1/10^12))

theorem broad_model_bound (hh : 0 ≤ H) (hb : 0 ≤ b) (hl : b ≤ 1) (u : ℝ) :
    |H*u^2-(b+1/10^12)| ≤ (H+1)*(2+u^2) := by
  rw [abs_le]
  constructor <;> linarith only [hh,hb,hl,sq_nonneg u,mul_nonneg hh (sq_nonneg u)]

theorem broad_error_nonneg (u : ℝ) : 0 ≤ broadError u := by
  unfold broadError broadPolynomial bellWeight
  positivity

end Patterns.Weighted.AxisFlow
