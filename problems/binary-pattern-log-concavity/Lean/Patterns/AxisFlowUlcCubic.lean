import Patterns.AxisFlowUlcLag

/-!
# The cubic correction to the triangular kernel

Use d = p − 2. The largest term of the correction is at index d.
A single falling-factorial formula handles all of its zero coefficients
on the right as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitWedge (d i : ℕ) : ℝ :=
  if i ≤ d then ((i+3).choose 3:ℝ) else ((2*d+3-i).choose 3:ℝ)

def hitRamp : Coeffs := boxes 1 1 0

theorem ramp_eval (t : ℕ) : hitRamp t = (t:ℝ)+1 := by
  simp [hitRamp,boxes,add_comm]

theorem ramp_pile (f : Coeffs) (s : ℕ) :
    hitRamp ⊛ hitPile f s = hitPile f (s+2) := by
  have he : boxes 1 0 0 = reservoir := by funext i; simp [boxes,reservoir]
  have hh : hitRamp = reservoir ⊛ reservoir := by
    rw [hitRamp,boxes_sum 1 0,he]
  rw [hh,Length.assoc,pile_prefix f (s+1),pile_prefix f s]

theorem wedge_nn (d i : ℕ) : 0 ≤ hitWedge d i := by
  unfold hitWedge
  split <;> positivity

theorem wedge_right (hi : d ≤ i) :
    hitWedge d i = ((2*d+3-i).choose 3:ℝ) := by
  rw [hitWedge]
  split
  · rw [show 2*d+3-i=i+3 by omega]
  rfl

theorem hit_choose_step (n k : ℕ) :
    (n.choose (k+1):ℝ) = n.choose k*((n:ℝ)-k)/(k+1:ℝ) := by
  rcases lt_or_ge n k with h|h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),Nat.choose_eq_zero_of_lt h]
    simp
  apply (eq_div_iff (by positivity : (k+1:ℝ) ≠ 0)).2
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using a

theorem hit_cubic (n : ℕ) :
    (n.choose 3:ℝ) = (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)/6 := by
  rw [hit_choose_step n 2,hit_choose_step n 1,hit_choose_step n 0,Nat.choose_zero_right]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
