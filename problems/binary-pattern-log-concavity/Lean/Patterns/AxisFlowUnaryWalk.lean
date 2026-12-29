import Patterns.AxisFlowDoubleGap

/-!
# The width-one row at a fixed dimer count

Every single tile has length one. The second
binomial counts the units of slack beyond the
minimum admissible number of dimers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_walk (s n r a : ℕ) : Space.walk 1 s n r a = shifted n s (a+r) := by
  induction r generalizing a with
  | zero => simp [Space.walk]
  | succ r ih =>
    rw [Space.walk,sum_range_succ,sum_range_zero,zero_add,ih,show a+0+1+r=a+(r+1) by omega]

theorem unary_before (hn : n+i < a+s+r) : core 1 s n r i a = 0 := by
  rw [core,unary_walk,shift_zero (by omega : n < a+i*1+(r-2*i)+s),mul_zero]

theorem unary_core (hn : n+i = a+s+r+l) :
    core 1 s n r i a = ((r-i).choose i:ℝ)*((s+l).choose l:ℝ) := by
  by_cases hr : 2*i ≤ r
  · rw [core,unary_walk,shifted_complement
      (show n=a+i*1+(r-2*i)+s+l by omega)]
  rw [over (by omega : r < 2*i),Nat.choose_eq_zero_of_lt (by omega : r-i < i),
    Nat.cast_zero,zero_mul]

def unaryPart (s n r a : ℕ) (z : ℝ) (i : ℕ) := z^i*core 1 s n r i a

def unarySum (s n r a m : ℕ) (z : ℝ) := ∑ i ∈ range (m+1), unaryPart s n r a z i

def unaryLead (z : ℝ) (r i : ℕ) := z^i*((r-i).choose i:ℝ)

theorem unary_start (hn : n+d=a+s+r) (z : ℝ) :
    unaryPart s n r a z d = unaryLead z r d := by
  rw [unaryPart,unaryLead,unary_core (l:=0) (by omega : n+d=a+s+r+0),
    Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem unary_nonneg (hz : 0 ≤ z) (s n r a i : ℕ) : 0 ≤ unaryPart s n r a z i :=
  mul_nonneg (pow_nonneg hz _) (core_nn _ _ _ _ _ _)

end Patterns.Weighted.AxisFlow
