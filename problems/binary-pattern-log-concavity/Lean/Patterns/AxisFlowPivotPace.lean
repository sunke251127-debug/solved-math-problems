import Patterns.AxisFlowPivotBalanceFixed

/-!
# The one-step cost of normalizing a score ratio

After multiplication by the two length factors only the quotient
of the last two box counts can increase. The last-part bound controls
this change uniformly over all bounded-part counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_price_step (hs : 1 ≤ s) (q t : ℕ) :
    (3*(s:ℝ)+2)*windowPrice 5 s q (t+1) ≤
      (3*s+3)*windowPrice 5 s q t := by
  have hp : 1 ≤ 5 := by decide
  have hw := (window_price_pos hp s q (t+1)).le
  by_cases ht : 5 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ht
    have h₁ := window_price_loss (by decide : 2 ≤ 5) hs q hb.symm
    have h₂ := window_last_bound hp s q t
    have h₃ := window_last_scale hp s (q-1) (t+1)
    norm_num at h₃
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hw,mul_le_mul_of_nonneg_left h₃ hw]
  rw [window_price_early (by omega : t+1 < 5),window_price_early (by omega : t < 5)]
  linarith

theorem level_time (hp : 1 ≤ p) (s q : ℕ) : Antitone (windowLevel p s q) := by
  intro t v h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (window_share_time hp s (q-1) h) (Nat.cast_nonneg q))

def fivePace (s : ℕ) : ℝ := (3*(s:ℝ)+6)/(3*(s:ℝ)+5)

theorem five_pace_pos (s : ℕ) : 0 < fivePace s := by unfold fivePace; positivity

theorem five_rate_step (s q t : ℕ) :
    ((t:ℝ)+2)*(t+3)*scoreRate 5 s q (t+1) ≤
      fivePace s*(((t:ℝ)+1)*(t+2)*scoreRate 5 s q t) := by
  have hp : 1 ≤ 5 := by decide
  have hs : 1 ≤ s+1 := by omega
  have he : windowPrice 5 (s+1) q (t+1) ≤ fivePace s*windowPrice 5 (s+1) q t := by
    rw [fivePace,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h := five_price_step hs q t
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

end Patterns.Weighted.AxisFlow
