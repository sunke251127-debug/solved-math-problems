import Patterns.AxisFlowDelayPay

/-!
# The reverse boundary from width seven

Retaining seven consecutive steps doubles the coefficient
available in the reverse count. The scalar test needs
only a quadratic square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem power (hp : 7 ≤ L) (hx : 0 ≤ x) :
    36*x*(L*x+1) ≤ L*((1+x)^7-1) := by
  have he : 36*x*(x+1/7) ≤ (1+x)^7-1 := by
    rw [← sub_nonneg]
    apply le_trans (show 0 ≤ 35*x*(x-3/14)^2 by positivity)
    rw [← sub_nonneg]
    ring_nf
    positivity
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_right hp hx]

theorem seven_gate (hp : 7 ≤ p) (s t : ℕ) :
    36*((s:ℝ)+1)*((p:ℝ)*(s+1)+((t+p:ℕ):ℝ))*boxes p (s+1) 0 t ≤
      (p:ℝ)*((t+p:ℕ):ℝ)^2*boxes p s 1 (t+p) := by
  have hn : 0 < t+p := by omega
  have hh := boxes_cut p s 0 (t+p)
  rw [if_pos (by omega : p ≤ t+p),Nat.add_sub_cancel] at hh
  rw [hh]
  have hx := (five_steps (by omega : t+7 ≤ t+p) hn p s).trans
    (boxes_increasing p (s+1) 0 (show t+7 ≤ t+p by omega))
  have he := SlotDelay.power (by exact_mod_cast hp : 7 ≤ (p:ℝ))
    (show 0 ≤ ((s:ℝ)+1)/((t+p:ℕ):ℝ) by positivity)
  have hy : 36*(((s:ℝ)+1)/((t+p:ℕ):ℝ))*((p:ℝ)*(((s:ℝ)+1)/((t+p:ℕ):ℝ))+1)*
      boxes p (s+1) 0 t ≤ (p:ℝ)*(boxes p (s+1) 0 (t+p)-boxes p (s+1) 0 t) := by
    linarith only [mul_le_mul_of_nonneg_right he (boxes_nn p (s+1) 0 t),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) p)]
  have ht : 0 < ((t+p:ℕ):ℝ) := by exact_mod_cast hn
  field_simp at hy
  linarith only [hy]

theorem boxes_bound (hp : 7 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u) (ht : t+p ≤ v+1) :
    72*(s+1:ℝ)^2*boxes p (s+1) 0 t*boxes p (s-1) (u-1) (v+2) ≤
      2*((s:ℝ)+u)^2*(boxes p s 1 (t+p)*boxes p s u v) := by
  have hx := boxes_nn p (s+1) 0 t
  have hy := boxes_nn p s u v
  have hn : 0 < ((t+p:ℕ):ℝ) := by exact_mod_cast (show 0 < t+p by omega)
  have hl := mul_le_mul_of_nonneg_right (seven_gate hp s t)
    (show 0 ≤ ((s:ℝ)+u)^2*boxes p s u v by positivity)
  have hr := mul_le_mul_of_nonneg_right (ceiling_at (by omega : 1 ≤ p) hs hu ht)
    (show 0 ≤ 36*((s:ℝ)+1)*boxes p (s+1) 0 t by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)*((t+p:ℕ):ℝ)^2 by
    have : 0 < p := by omega
    positivity)
  linarith only [hl,hr]

end SlotDelay

end Patterns.Weighted.AxisFlow
