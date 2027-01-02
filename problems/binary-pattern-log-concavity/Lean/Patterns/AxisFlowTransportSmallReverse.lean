import Patterns.AxisFlowTransportSmallForward

/-!
# A reverse test using the first term alone

For every score the first binomial coefficient in the expansion
is at least half the square of the reduced width. A width penalty
of 336 therefore covers the entire reverse term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem first_previous (hp : 2 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    ((p:ℝ)-1)^2*(1/2) ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hh := triangle_low p (s-1) q t 1 (p-2)
  rw [Nat.sub_add_cancel hs,show 1+1+(p-2)=p by omega] at hh
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _)]
  apply le_trans (mul_le_mul_of_nonneg_right (four_factor_zero hp') (boxes_nn _ _ _ _))
  exact hh.trans (tail_two (by omega) _ _ _)

theorem small_reverse (hp : 2 ≤ p) (hs : 1 ≤ s) (ha : 0 ≤ A)
    (he : 336 ≤ A*((p:ℝ)-1)^2) (k : ℕ) : ReverseCertificate p k s A 0 := by
  intro q m t hq hm
  have hl : 168 ≤ A*prevRate p s q (t+2) := by
    linarith only [he,mul_le_mul_of_nonneg_left (first_previous hp hs q (t+2)) ha]
  have hr : (k:ℝ)+1 ≤ 2*((m:ℝ)+1) := by exact_mod_cast hm
  have hu : (q:ℝ)+2 ≤ (k:ℝ)+1 := by exact_mod_cast (by omega : q+2 ≤ k+1)
  have hh := mul_le_mul hr hl (by norm_num) (by positivity)
  rw [ScoreBudget,reverse_cost_mul]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (k:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
