import Patterns.AxisFlowSevenStep

/-!
# Accumulating the growth along the early steps

Each earlier denominator is at most the final one.
Monotonicity of the normalized rate absorbs the change.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem repeat_delay (hs : 4 ≤ s) (hq : q+2*d ≤ s) (ht : t+5*d ≤ s+q+1) :
    (2*((s:ℝ)+q+2*d)+3*d)*(((t:ℝ)+1)*(t+2)*scoreRate 7 s q t) ≤
      2*((s:ℝ)+q+2*d)*((((t+5*d:ℕ):ℝ)+1)*(((t+5*d:ℕ):ℝ)+2)*
        scoreRate 7 s (q+2*d) (t+5*d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := step hs (by omega : q+2*d+2 ≤ s) (by omega : t+5*d+5 ≤ s+(q+2*d)+1)
    rw [show ((q+2*d:ℕ):ℝ)=(q:ℝ)+2*d by simp] at he
    have hh := WindowSlope.iterate (by decide : 5 ≤ 7) hs (by omega : q+2*d ≤ s) t
    rw [show (7:ℕ)-2=5 by decide] at hh
    rw [Nat.mul_succ 2,Nat.mul_succ 5,← Nat.add_assoc t,← Nat.add_assoc q,Nat.cast_succ]
    linarith only [he,hh,ih (by omega) (by omega)]

theorem early_factor (hs : 4 ≤ s) (hq : q+2*d ≤ s) (hw : q+2*d ≤ u)
    (hv : v ≤ t+5*d) (ht : t+5*d ≤ s+q+1) :
    scoreRate 7 s q t ≤
      ((((t:ℝ)+5*d+1)*(t+5*d+2)*(2*((s:ℝ)+q+2*d)))/
        (((t:ℝ)+1)*(t+2)*(2*((s:ℝ)+q+2*d)+3*d)))*scoreRate 7 s u v := by
  have hp : 1 ≤ 7 := by decide
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have he := repeat_delay hs hq ht
  push_cast at he
  have h₁ := score_rate_falls hp s (q+2*d) hv
  have h₂ := score_rate_gates hp s (q+2*d) (u-(q+2*d)) v
  rw [Nat.add_sub_of_le hw] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (show 0 ≤ ((t:ℝ)+5*d+1)*(t+5*d+2)*(2*((s:ℝ)+q+2*d)) by positivity)]

end Seven

end Patterns.Weighted.AxisFlow
