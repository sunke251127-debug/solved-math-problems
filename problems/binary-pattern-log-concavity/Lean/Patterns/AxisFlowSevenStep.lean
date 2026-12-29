import Patterns.AxisFlowSevenProduct

/-!
# Quantitative growth over one five-step delay

The denominator tracks the combined number of parts. It changes
by two at each stage of the comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem step (hs : 4 ≤ s) (hq : q+2 ≤ s) (ht : t+5 ≤ s+q+1) :
    (2*((s:ℝ)+q+2)+3)*(((t:ℝ)+1)*(t+2)*scoreRate 7 s q t) ≤
      2*((s:ℝ)+q+2)*((((t+5:ℕ):ℝ)+1)*(((t+5:ℕ):ℝ)+2)*scoreRate 7 s (q+2) (t+5)) := by
  have hp : 1 ≤ 7 := by decide
  have hm : 1 ≤ s+1 := by omega
  have hu : 1 ≤ s+1+1 := by omega
  have hv : (q:ℝ)+2 ≤ s := by exact_mod_cast hq
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : windowLevel 7 (s+1) q (t+1) ≤ (s:ℝ)+q+2 := by
    have he := window_level_le 7 (s+1) q (t+1)
    push_cast at he
    linarith only [he]
  have h₂ : windowLevel 7 (s+1+1) q t ≤ (s:ℝ)+q+2 := by
    have he := window_level_le 7 (s+1+1) q t
    push_cast at he
    linarith only [he]
  have h₃ := level (by omega : 1 ≤ s) (by omega : q+1 ≤ s) (by omega : t+1+4 ≤ s+q+1)
  rw [show t+1+5=t+5+1 by omega] at h₃
  have h₄ := level hm (by omega : q+1 ≤ s+1) (by omega : t+4 ≤ s+1+q+1)
  have ha := window_level_nn hp hm q (t+1)
  have hb := window_level_nn hp hu q t
  have hc := (window_price_pos hp (s+1) q t).le
  have hd := (window_price_pos hp (s+1) (q+2) (t+5)).le
  have hh := product (by linarith only [hs',Nat.cast_nonneg (α:=ℝ) q] : 6 ≤ (s:ℝ)+q+2)
    (by linarith only [hv] : (s:ℝ)+q+2 ≤ 2*((s:ℝ)+2))
    ha hb hc hd h₁ h₂ (price hq ht)
  have he := mul_le_mul h₃ h₄ (by positivity) (window_level_nn hp hm _ _)
  have h := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hd)
    (by positivity))
  rw [window_factor hp hm,window_factor hp hm,Nat.add_sub_cancel] at h
  exact h

end Seven

end Patterns.Weighted.AxisFlow
