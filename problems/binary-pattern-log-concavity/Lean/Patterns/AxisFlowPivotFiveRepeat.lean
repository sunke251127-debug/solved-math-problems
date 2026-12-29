import Patterns.AxisFlowPivotFiveStep

/-!
# Iterating the stronger step at short lengths

The accumulated growth is at least linear in the number of steps.
One final time shift then gives a smaller upper bound for the
forward comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_repeat (hs : 4 ≤ s) (hq : q+2*d ≤ s) (ht : 2*(t+3*d) ≤ s) :
    (5*(s:ℝ)+7*d)*(((t:ℝ)+1)*(t+2)*scoreRate 5 s q t) ≤
      5*(s:ℝ)*((((t+3*d:ℕ):ℝ)+1)*(((t+3*d:ℕ):ℝ)+2)*
        scoreRate 5 s (q+2*d) (t+3*d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := early_step hs (by omega : q+2*d+2 ≤ s) (by omega : 2*(t+3*d+3) ≤ s)
    have hh := WindowSlope.iterate (by decide : 5 ≤ 5) hs (by omega : q+2*d ≤ s) t
    rw [show (5:ℕ)-2=3 by decide] at hh
    rw [Nat.mul_succ 2,Nat.mul_succ 3,← Nat.add_assoc t,← Nat.add_assoc q,Nat.cast_succ]
    linarith only [he,hh,ih (by omega) (by omega)]

theorem early_lead (hs : 4 ≤ s) (hq : q+2*d ≤ s) (hw : q+2*d ≤ u)
    (hv : v+1 ≤ t+3*d) (hl : l ≤ d) (ht : 2*(t+3*l) ≤ s) :
    scoreRate 5 s q t ≤
      (fiveLead s t d*(5*(s:ℝ)/(5*s+7*l)))*scoreRate 5 s u v := by
  have hp : 1 ≤ 5 := by decide
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have he₀ := early_repeat hs (by omega : q+2*l ≤ s) ht
  have hh₀ := WindowSlope.iterate (by decide : 5 ≤ 5) hs
    (by omega : q+2*l+2*(d-l) ≤ s) (t+3*l)
  rw [show (5:ℕ)-2=3 by decide,show t+3*l+3*(d-l)=t+3*d by omega,
    show q+2*l+2*(d-l)=q+2*d by omega] at hh₀
  have he := he₀.trans (mul_le_mul_of_nonneg_left hh₀ (by positivity))
  obtain ⟨b,hb⟩ : ∃ b, t+3*d=b+1 := ⟨t+3*d-1,by omega⟩
  rw [hb,Nat.cast_succ] at he
  have hh := five_rate_step s (q+2*d) b
  have ha := score_rate_gates hp s (q+2*d) (u-(q+2*d)) b
  rw [Nat.add_sub_of_le hw] at ha
  have hf := ha.trans (score_rate_falls hp s u (by omega : v ≤ b))
  have hp' := five_pace_pos s
  rw [fiveLead,show (t:ℝ)+3*d = (b:ℝ)+1 by exact_mod_cast hb]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hh hs'.le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ s*fivePace s*((b:ℝ)+1)*(b+2) by positivity)]

end FiveMoment

end Patterns.Weighted.AxisFlow
