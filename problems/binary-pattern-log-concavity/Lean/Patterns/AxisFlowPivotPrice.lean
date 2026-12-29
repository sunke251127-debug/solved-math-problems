import Patterns.AxisFlowPivotGain

/-!
# Pay the price change for two new slots

The cost of the last point in the window is bounded by
five over the width times the higher share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem scaled (hp : 7 ≤ p) (hs : 4 ≤ s) :
    ((s:ℝ)+1)*(2/((p:ℝ)-1))+((s:ℝ)-1)*(2/((p:ℝ)+1)) ≤
      ((s:ℝ)+1)*(5/(p:ℝ)) := by
  have hh : 7 ≤ (p:ℝ) := by exact_mod_cast hp
  have hv : 4 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left
      (show 5 ≤ (p:ℝ)^2 by nlinarith) (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_nonneg h₂.le h₁.le]

theorem allowance (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : q+2 ≤ s)
    (t : ℕ) :
    windowLast p s (q-1) t*(windowLevel p (s+1) q t+
      (5/(p:ℝ))*windowShare p (s+1) (q-1) t) ≤
    ((s:ℝ)+1)*(5/(p:ℝ))*windowShare p (s+1) (q-1) t := by
  have hp' : 1 ≤ p := by omega
  have hx : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  have hy : 0 ≤ (s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ s))
  have h₁ : windowLast p s (q-1) t ≤ 2/((p:ℝ)-1)*windowShare p (s+1) (q-1) t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hx]
    linarith only [window_last_share hp' s (q-1) t]
  have h₂ : windowLast p s (q-1) t ≤ 2/((p:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [window_last_scale hp' s (q-1) t]
  have h₃ : (q:ℝ)+(5/(p:ℝ)) ≤ (s:ℝ)-1 := by
    have h₄ : 5/(p:ℝ) ≤ 1 := by
      have hh : 7 ≤ (p:ℝ) := by exact_mod_cast hp
      rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]
      linarith
    linarith only [h₄,show (q:ℝ)+2 ≤ s by exact_mod_cast hq]
  have ha := window_share_nn hp' (by omega : 1 ≤ s+1) (q-1) t
  rw [windowLevel,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right (scaled hp hs) ha,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hy ha),
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg (window_last_nn p s (q-1) t) ha)]

end WindowSlope

end Patterns.Weighted.AxisFlow
