import Patterns.AxisFlowTransportWindowGrow

/-!
# Covering the relative change of the price

The share estimate pays for the free count and the estimate
for all the triangular weights pays for the bounded count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_margin_scaled (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) :
    ((s:ℝ)+1)*(2/((p:ℝ)-1))+((s:ℝ)-1)*(2/((p:ℝ)+1)) ≤
      ((s:ℝ)+1)*windowMargin p s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (window_margin_lower hp hu hs)
    (show 0 ≤ (s:ℝ)+1 by positivity))
  apply le_of_eq
  have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  field_simp
  <;> ring

theorem window_allowance (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) (hq : q+2 ≤ s)
    (t : ℕ) :
    windowLast p s (q-1) t*(windowLevel p (s+1) q t+
      windowMargin p s*windowShare p (s+1) (q-1) t) ≤
    ((s:ℝ)+1)*windowMargin p s*windowShare p (s+1) (q-1) t := by
  have hp' : 1 ≤ p := by omega
  have hx : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  have hy : 0 ≤ (s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ s))
  have h₁ : windowLast p s (q-1) t ≤ 2/((p:ℝ)-1)*windowShare p (s+1) (q-1) t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hx]
    linarith only [window_last_share hp' s (q-1) t]
  have h₂ : windowLast p s (q-1) t ≤ 2/((p:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [window_last_scale hp' s (q-1) t]
  have h₃ : (q:ℝ)+windowMargin p s ≤ (s:ℝ)-1 := by
    linarith only [window_margin_le hs p,show (q:ℝ)+2 ≤ s by exact_mod_cast hq]
  have ha := window_share_nn hp' (by omega : 1 ≤ s+1) (q-1) t
  rw [windowLevel,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right (window_margin_scaled hp hu hs) ha,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hy ha),
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg (window_last_nn p s (q-1) t) ha)]

end Patterns.Weighted.AxisFlow
