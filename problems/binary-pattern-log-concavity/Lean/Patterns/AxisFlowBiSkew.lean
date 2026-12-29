import Patterns.AxisFlowBiBinPower

/-!
# Skew symmetry of the exceptional layers

A quadratic power has symmetric coefficients even though its even
and odd positions do not interlace monotonically.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def Skew (F : Series) : Prop := ∀ i j : ℕ, entry F j i = -entry F i j

theorem Skew.add (hf : Skew F) (hg : Skew G) : Skew (F+G) := by
  intro i j
  rw [entry_add,entry_add,hf i j,hg i j]
  ring

theorem Skew.sub (hf : Skew F) (hg : Skew G) : Skew (F-G) := by
  intro i j
  rw [entry_sub,entry_sub,hf i j,hg i j]
  ring

theorem Skew.step_jump (hf : Skew F) : Skew (F*jump) := by
  intro i j
  rw [mul_comm F,jump,add_mul,entry_add,entry_add,entry_x,entry_x,entry_y,entry_y]
  rw [hf (i-2) j,hf i (j-2)]
  split_ifs <;> ring

theorem Skew.power (hf : Skew F) (m : ℕ) : Skew (F*jump^m) := by
  induction m with
  | zero => rwa [pow_zero,mul_one]
  | succ m ih => rw [pow_succ,← mul_assoc]; exact ih.step_jump

theorem Good.skew_power (hf : Good F) (m : ℕ) : Skew (F*jump^m) :=
  Skew.power hf.skew m

theorem entry_delta_pow (d m i j : ℕ) :
    entry (delta d*jump^m) i j =
      if i+j=d+2*m then stride m 0 i-stride m d i else 0 := by
  have hx := entry_shift_pow d 0 m i j
  have hy := entry_shift_pow 0 d m i j
  rw [pow_zero,mul_one,Nat.add_zero] at hx
  rw [pow_zero,one_mul,Nat.zero_add] at hy
  rw [delta,sub_mul,entry_sub,hy,hx]
  split <;> ring

end Bi

end Patterns.Weighted.AxisFlow
