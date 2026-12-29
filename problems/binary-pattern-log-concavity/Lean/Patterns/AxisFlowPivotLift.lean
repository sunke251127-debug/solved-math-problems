import Patterns.AxisFlowPivotDiagonal

/-!
# Scaling the lower score row before summation

The common factor (s+1)/s keeps the diagonal terms nonpositive
in the scaled minor. The preceding coefficient in each pair is
scaled as well, so its cost in the final gap is unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def scoreLift (s : ℕ) : ℝ := ((s:ℝ)+1)/s

theorem score_lift_pos (hs : 1 ≤ s) : 0 < scoreLift s := by
  have ht : 0 < s := by omega
  unfold scoreLift
  positivity

theorem score_lift_mul (hs : 1 ≤ s) : scoreLift s*s = (s:ℝ)+1 := by
  have ht : 0 < s := by omega
  exact div_mul_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)

theorem score_lift_le (hs : 1 ≤ s) : 1 ≤ scoreLift s := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  rw [score_lift_mul hs,one_mul]
  linarith

theorem lift_order_pos (c : Center) : 1 ≤ orderAt c :=
  c.hk.trans (slot_range c).2.1

def liftLeft (c : Center) (i : ℕ) := scoreLift (orderAt c)*hitCoeff c (c.k-1) i

theorem lift_diagonal (c : Center) (i : ℕ) :
    liftLeft c i*hitCoeff c (c.k+1) i ≤ hitCoeff c c.k i^2 := by
  have hs := lift_order_pos c
  apply le_of_mul_le_mul_right _
    (show (0:ℝ) < orderAt c by exact_mod_cast (show 0 < orderAt c by omega))
  unfold liftLeft
  rw [mul_assoc (scoreLift _),mul_right_comm,score_lift_mul hs,mul_comm _ (orderAt c:ℝ)]
  exact hit_diagonal_gain c i

theorem lift_row (hz : 0 ≤ z) (hh : (c.k-1+rowShift c)/2 ≤ N) :
    hitTotal N (weigh z (liftLeft c)) = scoreLift (orderAt c)*c.row z (c.k-1) := by
  rw [← hit_row (c:=c) (k:=c.k-1) (N:=N) hz hh]
  simp only [hitTotal,weigh,liftLeft,mul_sum,mul_left_comm]

end Patterns.Weighted.AxisFlow
