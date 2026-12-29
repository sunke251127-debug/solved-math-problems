import Patterns.AxisFlowUlcFloor
import Patterns.AxisFlowTuran

/-!
# Shifting coefficient arrays with a zero prefix

Shifts in the length variable keep the boundary at zero, even for rows
with a nonzero constant term. This convention lets us clear the negative
powers in the two translations together.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitLag (d : ℕ) (f : Coeffs) (i : ℕ) := if d ≤ i then f (i-d) else 0

theorem lag_add (d t : ℕ) (f : Coeffs) : hitLag d f (d+t) = f t := by
  simp [hitLag]

theorem lag_zero (f : Coeffs) : hitLag 0 f = f := by
  funext i
  simp [hitLag]

theorem lag_succ (d : ℕ) (f : Coeffs) : hitLag (d+1) f = prior (hitLag d f) := by
  funext i
  cases i <;> simp [hitLag,prior]

theorem prior_left (f g : Coeffs) : prior f ⊛ g = prior (f ⊛ g) := by
  funext i
  cases i with
  | zero => simp [convolve,prior]
  | succ t => exact prior_product f g t

theorem lag_left (d : ℕ) (f g : Coeffs) : hitLag d f ⊛ g = hitLag d (f ⊛ g) := by
  induction d with
  | zero => rw [lag_zero,lag_zero]
  | succ d ih => rw [lag_succ,prior_left,ih,lag_succ]

theorem lag_right (d : ℕ) (f g : Coeffs) : f ⊛ hitLag d g = hitLag d (f ⊛ g) := by
  rw [Length.comm,lag_left,Length.comm g f]

theorem lag_twice (a b : ℕ) (f : Coeffs) : hitLag a (hitLag b f) = hitLag (a+b) f := by
  induction a with
  | zero => rw [lag_zero,zero_add]
  | succ a ih => rw [lag_succ,ih,show a+1+b=a+b+1 by omega,lag_succ]

theorem hit_scale (x : ℝ) (f g : Coeffs) :
    (x • f) ⊛ g = x • (f ⊛ g) := by
  funext i
  simp [convolve,mul_sum,mul_assoc]

end Patterns.Weighted.AxisFlow
