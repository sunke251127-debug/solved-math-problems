import Patterns.AxisFlowTransportBudget

/-!
# Two free-index factors at a common scale

The increase in the free index is controlled by the number of new slots.
Measure both factors against the score plus one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem rate_increase (hx : 0 < X) (hxy : X ≤ Y) (hh : 0 ≤ E) :
    Y+E ≤ Y*(1+E/X) := by
  have he : E ≤ Y*(E/X) := by
    rw [← mul_div_assoc,le_div_iff₀ hx,mul_comm]
    exact mul_le_mul_of_nonneg_right hxy hh
  rw [mul_add,mul_one]
  linarith only [he]

theorem score_rate_square (hp : 1 ≤ p) (hs : k ≤ s) (ht : t ≤ v) (hq : q ≤ u) :
    scoreRate p s u v ≤ (1+((u:ℝ)-q)/(k+1:ℝ))^2*scoreRate p s q t := by
  have he := score_rate_move hp ht s q (u-q)
  rw [Nat.add_sub_of_le hq,Nat.cast_sub hq] at he
  have hk : (k:ℝ) ≤ s := by exact_mod_cast hs
  have hh : 0 ≤ (u:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast hq)
  have hl := rate_increase (by positivity : 0 < (k:ℝ)+1)
    (by linarith : (k:ℝ)+1 ≤ (s:ℝ)+1) hh
  have hr := rate_increase (by positivity : 0 < (k:ℝ)+1)
    (by linarith : (k:ℝ)+1 ≤ (s:ℝ)+2) hh
  have hm := mul_le_mul hl hr (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ((s:ℝ)+1)*(s+2) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hm (score_rate_pos hp s q t).le]

def upperFactor (X Y L : ℝ) : ℝ := Y/X*(1+(Y-X)/L)^2

theorem upper_factor_cross (hx : 0 < X) (hy : 0 ≤ Y) (hd : 0 ≤ D) (hc : C ≤ D)
    (hb : 0 ≤ B)
    (he : B ≤ (1+(Y-X)/L)^2*A) :
    C*(Y*B) ≤ upperFactor X Y L*(D*(X*A)) := by
  have hh := mul_le_mul hc he hb hd
  unfold upperFactor
  rw [show Y/X*(1+(Y-X)/L)^2*(D*(X*A)) = Y*(D*((1+(Y-X)/L)^2*A)) by field_simp <;> ring]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hy

end Patterns.Weighted.AxisFlow
