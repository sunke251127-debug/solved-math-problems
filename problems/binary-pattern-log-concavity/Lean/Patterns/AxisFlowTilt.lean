import Mathlib.Algebra.Order.Floor.Ring
import Patterns.AxisFlowSpread

/-!
# Exponential tilting of a finite binomial row

The maximum is at the integer part of M, with
(1−q) M = s. The consecutive difference telescopes
against the square of the distance to M−1/2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

structure Tilt (s : ℕ) (q M : ℝ) : Prop where
  order : 256 ≤ s
  lower : 9/10 ≤ q
  upper : q < 1
  pos : 0 < M
  eq : (1-q)*M = s

def binHeight (s : ℕ) (q : ℝ) (j : ℕ) := (j.choose s:ℝ)*q^j

def squareDist (M : ℝ) (j : ℕ) := ((j:ℝ)+1/2-M)^2

theorem Tilt.q_pos (h : Tilt s q M) : 0 < q := lt_of_lt_of_le (by norm_num) h.lower

theorem Tilt.s_pos (h : Tilt s q M) : 0 < (s:ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.order)

theorem Tilt.size (h : Tilt s q M) : 10*(s:ℝ) ≤ M := by
  linarith only [h.eq,mul_le_mul_of_nonneg_right h.lower h.pos.le]

theorem Tilt.large (h : Tilt s q M) : 2560 ≤ M := by
  linarith only [h.size,show (256:ℝ) ≤ s by exact_mod_cast h.order]

theorem Tilt.nn (h : Tilt s q M) (i : ℕ) : 0 ≤ binHeight s q i :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.q_pos.le _)

theorem Tilt.peak_pos (h : Tilt s q M) : 0 < binHeight s q ⌊M⌋₊ := by
  have hi := Nat.le_floor (show (s:ℝ) ≤ M by linarith only [h.size,h.s_pos])
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (pow_pos h.q_pos _)

theorem height_ratio (s : ℕ) (q : ℝ) (i : ℕ) :
    ((i:ℝ)+1-s)*binHeight s q (i+1) = q*((i:ℝ)+1)*binHeight s q i := by
  by_cases h : s ≤ i+1
  · have ht := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq i s)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at ht
    rw [binHeight,binHeight,pow_succ]
    linear_combination -(q^i*q)*ht
  simp [binHeight,Nat.choose_eq_zero_of_lt (by omega : i < s),
    Nat.choose_eq_zero_of_lt (by omega : i+1 < s)]

theorem Tilt.difference (h : Tilt s q M) (i : ℕ) :
    2*M*q*((i:ℝ)+1)*(binHeight s q (i+1)-binHeight s q i) =
      s*(squareDist M i-squareDist M (i+1))*binHeight s q (i+1) := by
  rw [squareDist,squareDist,Nat.cast_succ]
  linear_combination 2*M*height_ratio s q i -
    2*((i:ℝ)+1)*binHeight s q (i+1)*h.eq

end Patterns.Weighted.AxisFlow
