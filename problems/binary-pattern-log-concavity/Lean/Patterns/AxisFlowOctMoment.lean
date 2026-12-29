import Patterns.AxisFlowTrioNarrow

/-!
# An endpoint estimate starting at eight

The sum of eight powers has a linear minorant of slope 78.
Every further power contributes at least 39x/4.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem eight_sum (hx : 0 ≤ x) :
    78*x ≤ ∑ i ∈ range 8, (1+x)^i := by
  simp only [sum_range_succ,sum_range_zero]
  rw [← sub_nonneg]
  apply le_trans (show 0 ≤ (108+1069/10*x+729/10*x^2+65/2*x^3+17/2*x^4+x^5)*
    (x-27/100)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem average (hp : 8 ≤ p) (hx : 0 ≤ x) :
    39/4*p*x ≤ ∑ i ∈ range p, (1+x)^i := by
  induction p, hp using Nat.le_induction with
  | base =>
    push_cast
    linarith only [eight_sum hx]
  | succ p hp ih =>
    have h₁ : 39/4*x ≤ (1+x)^8 := by
      rw [← sub_nonneg]
      apply le_trans (show 0 ≤ 3*(x-1/3)^2 by positivity)
      rw [← sub_nonneg]
      ring_nf
      positivity
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,h₁.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) hp)]

end EightNine

end Patterns.Weighted.AxisFlow
