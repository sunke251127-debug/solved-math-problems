import Patterns.AxisFlowBiPrevious

/-!
# The coefficients of one cubic layer

The cubic contributes four consecutive shifts with weights 2, 4, 4, 2.
All four use the same quadratic power.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def cubicVal (n i : ℕ) : ℝ :=
  2*(stride n 0 i+2*stride n 1 i+2*stride n 2 i+stride n 3 i)

theorem cubic_terms :
    cubic=2*((xx^0*yy^3)+(xx^1*yy^2+xx^1*yy^2)+
      (xx^2*yy^1+xx^2*yy^1)+xx^3*yy^0) := by
  rw [cubic,together,layer_two]
  ring

theorem entry_cubic (n i j : ℕ) :
    entry (cubic*jump^n) i j =
      if i+j=3+2*n then cubicVal n i else 0 := by
  rw [cubic_terms,two_mul]
  simp only [add_mul,entry_add,entry_shift_pow,Nat.zero_add,Nat.add_zero,
    show (1:ℕ)+2=3 by decide,show (2:ℕ)+1=3 by decide]
  unfold cubicVal
  split <;> ring

def reserve (n : ℕ) : Series := ((n+1:ℕ):Series)*cubic*jump^n

theorem entry_reserve (n i j : ℕ) :
    entry (reserve n) i j =
      if i+j=3+2*n then ((n+1:ℕ):ℝ)*cubicVal n i else 0 := by
  rw [reserve,mul_assoc,entry_nat,entry_cubic]
  split <;> ring

theorem entry_delta_reserve (hi : d ≤ i) (hj : d ≤ j) (hs : i+j=d+3+2*n) :
    entry (delta d*reserve n) i j =
      ((n+1:ℕ):ℝ)*(cubicVal n i-cubicVal n (i-d)) := by
  rw [delta,sub_mul,entry_sub,entry_y,entry_x,if_pos hj,if_pos hi,
    entry_reserve,entry_reserve,if_pos (by omega : i+(j-d)=3+2*n),
    if_pos (by omega : i-d+j=3+2*n)]
  ring

end Bi

end Patterns.Weighted.AxisFlow
