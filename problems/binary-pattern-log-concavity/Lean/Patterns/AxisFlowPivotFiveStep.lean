import Patterns.AxisFlowPivotFiveProduct

/-!
# A quantitative step in the width-five comparison

As long as the shifted index is at most half the score parameter,
each increment by two bounded parts and three units of length
raises the scaled score ratio by a factor of at least 1 + 7/(5s).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_step (hs : 4 ≤ s) (hq : q+2 ≤ s) (ht : 2*(t+3) ≤ s) :
    (5*(s:ℝ)+7)*(((t:ℝ)+1)*(t+2)*scoreRate 5 s q t) ≤
      5*(s:ℝ)*((((t+3:ℕ):ℝ)+1)*(((t+3:ℕ):ℝ)+2)*scoreRate 5 s (q+2) (t+3)) := by
  have hp : 1 ≤ 5 := by decide
  have hm : 1 ≤ s+1 := by omega
  have hu : 1 ≤ s+1+1 := by omega
  have hv : (q:ℝ)+2 ≤ s := by exact_mod_cast hq
  have h₁ : windowLevel 5 (s+1) q (t+1) ≤ 2*(s:ℝ) := by
    have he := window_level_le 5 (s+1) q (t+1)
    push_cast at he
    linarith only [he,hv]
  have h₂ : windowLevel 5 (s+1+1) q t ≤ 2*(s:ℝ) := by
    have he := window_level_le 5 (s+1+1) q t
    push_cast at he
    linarith only [he,hv]
  have h₃ := early_level (by omega : 1 ≤ s) (by omega : 2*(t+1+2) ≤ s) q
  rw [show t+1+3=t+3+1 by omega] at h₃
  have h₄ := early_level hm (by omega : 2*(t+2) ≤ s+1) q
  have ha := window_level_nn hp hm q (t+1)
  have hb := window_level_nn hp hu q t
  have hc := (window_price_pos hp (s+1) q t).le
  have hd := (window_price_pos hp (s+1) (q+2) (t+3)).le
  have hh := early_product (show 0 < (s:ℝ) by exact_mod_cast (by omega : 0 < s))
    ha hb hc hd h₁ h₂ (early_price (by omega : 2*t ≤ s) q)
  have he := mul_le_mul h₃ h₄ (by positivity) (window_level_nn hp hm _ _)
  have h := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hd)
    (by positivity))
  rw [window_factor hp hm,window_factor hp hm,Nat.add_sub_cancel] at h
  exact h

end FiveMoment

end Patterns.Weighted.AxisFlow
