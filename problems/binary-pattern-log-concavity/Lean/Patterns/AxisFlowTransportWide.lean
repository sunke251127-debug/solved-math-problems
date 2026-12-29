import Patterns.AxisFlowTransportFourth

/-!
# A quadratic envelope for long changes in length

For a low score column, every marked pair uses two slots. This loss pays
for the factor involving the length in the upper component estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_ceiling (hp : 1 ≤ p) (hq : q+2*i ≤ s+1) (ht : t ≤ p*i) :
    ((t:ℝ)+1)*(t+2)*scoreRate p s q t ≤ 4*((s:ℝ)+1)*(s+2) := by
  rw [scoreRate,← mul_div_assoc,div_le_iff₀ (boxes_pos hp _ _ _)]
  apply le_trans (left_component hp s q t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ht' : (t:ℝ) ≤ p*(i:ℝ) := by exact_mod_cast ht
  have hq' : (q:ℝ)+2*i ≤ (s:ℝ)+1 := by exact_mod_cast hq
  have hl : ((s:ℝ)+q+1)*(1+t/((p:ℝ)*(s+2))) ≤ 2*((s:ℝ)+1) := by
    have he : ((s:ℝ)+q+1) ≤ 2*((s:ℝ)+1-i) := by linarith
    apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
    have hi : 0 ≤ (s:ℝ)+1-i := by linarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht' hi,
      show 0 ≤ (p:ℝ)*i*(i+1:ℝ) by positivity]
  rw [mul_right_comm]
  have hr : (s:ℝ)+q+2 ≤ 2*((s:ℝ)+2) := by linarith
  convert mul_le_mul hl hr (by positivity) (by positivity) using 1
  ring

theorem score_rate_floor (hp : 1 ≤ p) (s q t : ℕ) :
    ((s:ℝ)+1)*(s+2) ≤ ((t:ℝ)+1)*(t+2)*scoreRate p s q t := by
  rw [scoreRate,← mul_div_assoc,le_div_iff₀ (boxes_pos hp _ _ _)]
  exact (right_component p s q t).1

end Patterns.Weighted.AxisFlow
