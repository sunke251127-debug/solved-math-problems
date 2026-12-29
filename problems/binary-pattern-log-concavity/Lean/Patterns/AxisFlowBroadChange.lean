import Patterns.AxisFlowBroadEnvelope

/-!
# Separating the real and imaginary changes of the score

The pure rotation gives the quadratic term. The
remaining interaction is a product of displacements
whose real part is one order smaller than its norm.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadKernel (R b y : ℝ) (A : ℂ) :=
  phaseUnit (-y)*pulseChange R b (A*phaseUnit y)

theorem broad_change (R b y : ℝ) (A : ℂ) :
    broadKernel R b y A-↑(R*y^2-b:ℝ) =
      (R:ℂ)*(-phaseUnit (-y)*(phaseUnit y-1)^2-↑(y^2:ℝ))-
      (R:ℂ)*(A-1)^2*phaseUnit y-(b:ℂ)*(A-1)-
      (↑(2*R:ℝ):ℂ)*((A-1)*(phaseUnit y-1)) := by
  have he : phaseUnit (-y)*phaseUnit y = 1 := by
    rw [← phase_join,neg_add_cancel]
    simp [phaseUnit]
  unfold broadKernel pulseChange
  push_cast
  linear_combination (-(R:ℂ)*(A^2-1)*phaseUnit y+2*(R:ℂ)*(A-1)-(b:ℂ)*A)*he

theorem broad_change_small (hr : 0 ≤ R) (hb : 0 ≤ b) (hl : b ≤ 2)
    (hy : |y| ≤ 2*d) (he : R*y^2=H*u^2) (ha : ‖A-1‖ ≤ 3/2*d^2)
    (hh : R*‖A-1‖ ≤ 2*u^2/3) :
    ‖(R:ℂ)*(-phaseUnit (-y)*(phaseUnit y-1)^2-↑(y^2:ℝ))-
      (R:ℂ)*(A-1)^2*phaseUnit y-(b:ℂ)*(A-1)‖ ≤ (H*u^2/3+u^2+3)*d^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg hr (sq_nonneg y))
  have hm : R*y^4 ≤ 4*(H*u^2)*d^2 := by rw [← he]; linarith only [ht]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  simp only [norm_mul,norm_pow,phase_norm_one,Complex.norm_of_nonneg hr,Complex.norm_of_nonneg hb]
  linarith only [hm,mul_le_mul_of_nonneg_left (tiny_clock y) hr,
    mul_le_mul hh ha (norm_nonneg _) (by positivity),mul_le_mul hl ha (norm_nonneg _) (by norm_num)]

end Patterns.Weighted.AxisFlow
