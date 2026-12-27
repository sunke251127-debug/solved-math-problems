import Patterns.DimerSignBalance
import Patterns.DimerSignSlacks

/-!
# An exact comparison for the even penultimate coefficient

In the notation of small-pattern-sign, §5, use u=s+1 and t=y+p.
All length offsets are integers. A binomial with a negative slack
is zero, so this also covers a vanishing right neighbor.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open DimerSign

variable {p t i j : ℤ}

def order (s : ℕ) : ℝ := (s:ℝ)+1

def X (s : ℕ) (t i : ℤ) := D (s+1) (t-i)

def Y (s : ℕ) (t i : ℤ) := D s (t-i+1)

def Z (s : ℕ) (t p j : ℤ) := D (s+1+1) (t-p-j-1)

theorem order_pos (s : ℕ) : 0 < order s := by
  unfold order
  positivity

theorem X_nonneg (s : ℕ) (t i : ℤ) : 0 ≤ X s t i := D_nonneg _ _

theorem Y_step (s : ℕ) (h : i ≤ t) :
    Y s t i * ((t:ℝ)+1-i) = order s * X s t i := by
  rw [Y,X,lower_shift s (sub_nonneg.mpr h),Int.cast_sub,
    show (t:ℝ)+1-i=t-i+1 by ring,← mul_div_assoc]
  have hx : 0 ≤ (t:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast h)
  rw [div_mul_cancel₀ _ (by positivity),order,mul_comm]

theorem Z_step (s : ℕ) (t p j : ℤ) :
    Z s t p j * (order s+1) = ((t:ℝ)-p-j) * D (s+1) (t-p-j) := by
  rw [Z,upper_shift,Int.cast_sub,Int.cast_sub,Nat.cast_add,Nat.cast_one,
    order,← mul_div_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]

theorem slot (s : ℕ) (hp : p < t) (hi : i ≤ p) (hj : 0 ≤ j)
    {w : ℝ} (hw : 0 ≤ w)
    (hq : ((t:ℝ)-p-j)*((t:ℝ)+1) ≤ w*((t:ℝ)+1-i)) :
    (order s+1)*((t:ℝ)+1)*(Y s t i*Z s t p j) ≤
      order s*w*(X s t p*X s t (i+j)) := by
  have ho := order_pos s
  have hi' : (i:ℝ) < t := by exact_mod_cast (lt_of_le_of_lt hi hp)
  have hb : D (s+1) (t-p-j)*X s t i ≤ X s t p*X s t (i+j) :=
    by
      unfold X
      exact balance _ (by omega) (by omega) (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+1-i by linarith)
  calc
    _ = (Y s t i*((t:ℝ)+1-i))*(Z s t p j*(order s+1))*((t:ℝ)+1) := by ring
    _ = order s*(D (s+1) (t-p-j)*X s t i)*(((t:ℝ)-p-j)*((t:ℝ)+1)) := by
      rw [Y_step s (hi.trans hp.le),Z_step]
      ring
    _ ≤ order s*(D (s+1) (t-p-j)*X s t i)*(w*((t:ℝ)+1-i)) := by
      exact mul_le_mul_of_nonneg_left hq
        (mul_nonneg ho.le (mul_nonneg (D_nonneg _ _) (X_nonneg _ _ _)))
    _ ≤ order s*(X s t p*X s t (i+j))*(w*((t:ℝ)+1-i)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ho.le)
        (mul_nonneg hw (by linarith))
    _ = _ := by ring

end Patterns.Weighted.SmallSign
