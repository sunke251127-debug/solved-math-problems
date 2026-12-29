import Patterns.AxisFlowSevenRepeat

/-!
# A one-step bound for the normalized rate at width seven

The endpoint contribution costs at most one quarter.
The two level factors can only decrease with time.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem price_step (hs : 1 ≤ s) (q t : ℕ) :
    (4*(s:ℝ)+3)*windowPrice 7 s q (t+1) ≤
      (4*s+4)*windowPrice 7 s q t := by
  have hp : 1 ≤ 7 := by decide
  have hw := (window_price_pos hp s q (t+1)).le
  by_cases ht : 7 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ht
    have h₁ := window_price_loss (by decide : 2 ≤ 7) hs q hb.symm
    have h₂ := window_last_bound hp s q t
    have h₃ := window_last_scale hp s (q-1) (t+1)
    norm_num at h₃
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hw,mul_le_mul_of_nonneg_left h₃ hw]
  rw [window_price_early (by omega : t+1 < 7),window_price_early (by omega : t < 7)]
  linarith

def pace (s : ℕ) : ℝ := (4*(s:ℝ)+8)/(4*(s:ℝ)+7)

theorem pace_pos (s : ℕ) : 0 < pace s := by unfold pace; positivity

theorem rate_step (s q t : ℕ) :
    ((t:ℝ)+2)*(t+3)*scoreRate 7 s q (t+1) ≤
      pace s*(((t:ℝ)+1)*(t+2)*scoreRate 7 s q t) := by
  have hp : 1 ≤ 7 := by decide
  have hs : 1 ≤ s+1 := by omega
  have he : windowPrice 7 (s+1) q (t+1) ≤ pace s*windowPrice 7 (s+1) q t := by
    rw [pace,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h := price_step hs q t
    rw [Nat.cast_succ] at h
    linarith only [h]
  have hh := mul_le_mul (level_time hp (s+1) q (Nat.le_succ (t+1)))
    (level_time hp (s+1+1) q (Nat.le_succ t))
    (window_level_nn hp (by omega) _ _) (window_level_nn hp hs _ _)
  have ht := mul_le_mul hh he (window_price_pos hp _ _ _).le
    (mul_nonneg (window_level_nn hp hs _ _) (window_level_nn hp (by omega) _ _))
  rw [mul_left_comm _ (pace s),window_factor hp hs,window_factor hp hs,
    Nat.add_sub_cancel,Nat.cast_succ] at ht
  convert ht using 1
  ring

end Seven

end Patterns.Weighted.AxisFlow
