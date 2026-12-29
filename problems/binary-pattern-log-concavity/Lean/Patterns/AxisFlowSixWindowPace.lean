import Patterns.AxisFlowSixWindowRepeat

/-!
# Retaining one position in the forward comparison

The bound on the last term of a gate gives a common step estimate for all widths at least five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem price_step (h₀ : 5 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (3*(s:ℝ)+2)*windowPrice p s q (t+1) ≤
      (3*s+3)*windowPrice p s q t := by
  have hp : 1 ≤ p := by omega
  have hw := (window_price_pos hp s q (t+1)).le
  by_cases ht : p ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ht
    have h₁ := window_price_loss (by omega : 2 ≤ p) hs q hb.symm
    have h₂ := window_last_bound hp s q t
    have h₃ := window_last_scale hp s (q-1) (t+1)
    have h₄ : (5:ℝ) ≤ p := by exact_mod_cast h₀
    have h₅ : 6*windowLast p s (q-1) (t+1) ≤ 2 := by
      linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (window_last_nn p s (q-1) (t+1))]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hw,mul_le_mul_of_nonneg_left h₅ hw]
  rw [window_price_early (by omega : t+1 < p),window_price_early (by omega : t < p)]
  linarith

theorem rate_step (h₀ : 5 ≤ p) (s q t : ℕ) :
    ((t:ℝ)+2)*(t+3)*scoreRate p s q (t+1) ≤
      fivePace s*(((t:ℝ)+1)*(t+2)*scoreRate p s q t) := by
  have hp : 1 ≤ p := by omega
  have hs : 1 ≤ s+1 := by omega
  have he : windowPrice p (s+1) q (t+1) ≤ fivePace s*windowPrice p (s+1) q t := by
    rw [fivePace,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h := price_step h₀ hs q t
    rw [Nat.cast_succ] at h
    linarith only [h]
  have hh := mul_le_mul (level_time hp (s+1) q (Nat.le_succ (t+1)))
    (level_time hp (s+1+1) q (Nat.le_succ t))
    (window_level_nn hp (by omega) _ _) (window_level_nn hp hs _ _)
  have ht := mul_le_mul hh he (window_price_pos hp _ _ _).le
    (mul_nonneg (window_level_nn hp hs _ _) (window_level_nn hp (by omega) _ _))
  rw [mul_left_comm _ (fivePace s),window_factor hp hs,window_factor hp hs,
    Nat.add_sub_cancel,Nat.cast_succ] at ht
  convert ht using 1
  ring

end SixWindow

end Patterns.Weighted.AxisFlow
