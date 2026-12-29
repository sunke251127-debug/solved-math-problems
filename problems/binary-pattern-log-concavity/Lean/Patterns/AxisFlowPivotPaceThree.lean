import Patterns.AxisFlowPivotTurnApply

/-!
# Up to three steps of the normalized rate

Two terms in the same hit index may have slot counts differing by one.
The number of intervening length steps is then one, two or three.
The same upper bound also covers zero intervening steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_pace_one (s : ℕ) : 1 ≤ fivePace s := by
  rw [fivePace,le_div_iff₀ (by positivity)]
  linarith

theorem five_pace_cube (s : ℕ) :
    fivePace s^3 ≤ 1+1/((s:ℝ)+1) := by
  unfold fivePace
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

def paced (s q t : ℕ) := ((t:ℝ)+1)*(t+2)*scoreRate 5 s q t

theorem paced_steps (s q t d : ℕ) :
    paced s q (t+d) ≤ fivePace s^d*paced s q t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh : paced s q (t+d+1) ≤ fivePace s*paced s q (t+d) := by
      rw [paced,Nat.cast_succ,paced]
      convert five_rate_step s q (t+d) using 1
      ring
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih (five_pace_pos s).le)

theorem five_pace_three (s : ℕ) (hq : q ≤ u) (ht : v ≤ t) (hu : t ≤ v+3) :
    ((t:ℝ)+1)*(t+2)*scoreRate 5 s q t ≤
      fivePace s^3*(((v:ℝ)+1)*(v+2)*scoreRate 5 s u v) := by
  have hp : 1 ≤ 5 := by decide
  have hh := paced_steps s q v (t-v)
  rw [Nat.add_sub_of_le ht] at hh
  have he := score_rate_gates hp s q (u-q) v
  rw [Nat.add_sub_of_le hq] at he
  have hn := score_rate_pos hp s q v
  apply hh.trans
  exact mul_le_mul (pow_le_pow_right₀ (five_pace_one s) (show t-v ≤ 3 by omega))
    (mul_le_mul_of_nonneg_left he (by positivity)) (by unfold paced; positivity)
    (pow_nonneg (five_pace_pos s).le _)

end Patterns.Weighted.AxisFlow
