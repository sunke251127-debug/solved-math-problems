import Patterns.AxisFlowTinyCost

/-!
# Separating the three errors in the leading contribution

Compare the kernel at fixed amplitude, then compare
the amplitude with one, and finally pass from the
leading power to the Gaussian.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_norm (hh : 0 ≤ H) (hu : 0 ≤ u) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : ‖X‖ ≤ w) (hb : ‖X-(g:ℂ)‖ ≤ (u/68+1/1000)*u^2*w)
    (hm : ‖Y‖ ≤ 101/100) (hn : ‖Y-1‖ ≤ 201/100*t+1/10000)
    (hk : ‖Z-↑(H*u^2:ℝ)‖ ≤ H*tinyCost u) :
    ‖X*Y*Z-↑(H*(u^2*g):ℝ)‖ ≤ H*w*
      (101/100*tinyCost u+(201/100*t+1/10000)*u^2+(u/68+1/1000)*u^4) := by
  have he : X*Y*Z-↑(H*(u^2*g):ℝ) =
      X*Y*(Z-↑(H*u^2:ℝ))+X*(Y-1)*↑(H*u^2:ℝ)+(X-(g:ℂ))*↑(H*u^2:ℝ) := by
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ H*u^2)]
  have h₁ := mul_le_mul (mul_le_mul ha hm (norm_nonneg _) hw) hk (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul ha hn (norm_nonneg _) hw)
    (show 0 ≤ H*u^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ H*u^2 by positivity)
  linarith only [h₁,h₂,h₃]

def tinyError (u : ℝ) :=
  22/1000+(16*u+77*u^3+16*u^5)/1000*bellWeight u

theorem tiny_polynomial (hu : 0 ≤ u) (hs : 34*t ≤ u) :
    101/100*tinyCost u+(201/100*t+1/10000)*u^2+(u/68+1/1000)*u^4 ≤
      21/1000+(16*u+77*u^3+16*u^5)/1000 := by
  have h₁ := mul_nonneg hu (sq_nonneg (u-1))
  have h₂ := mul_nonneg (pow_nonneg hu 3) (sq_nonneg (u-1))
  unfold tinyCost
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hs (sq_nonneg u),sq_nonneg u,
    pow_nonneg hu 3,pow_nonneg hu 4,pow_nonneg hu 5]

end Patterns.Weighted.AxisFlow
