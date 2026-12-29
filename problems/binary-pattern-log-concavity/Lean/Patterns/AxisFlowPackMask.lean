import Patterns.AxisFlowPackDigits

/-!
# One guard bit per coefficient

The mask is a geometric sum in base 2^(w+1).
The quotient form lets the kernel evaluate the
entire mask without a loop over coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {B n i w a b : ℕ} {f g : ℕ → ℕ}

def base (w : ℕ) := 2^(w+1)
def mask (w n : ℕ) := ((base w)^n-1)/(base w-1)*2^w

theorem base_eq (w : ℕ) : base w = 2^w*2 := pow_succ _ _

theorem guard_lt (w : ℕ) : 2^w < base w := by
  rw [base_eq]
  have : 0 < 2^w := by positivity
  omega

theorem geometric (h : 1 < B) (n : ℕ) : B^n-1 = (B-1)*(∑ i ∈ range n, B^i) := by
  have he : (B-1)*(∑ i ∈ range n, B^i)+1 = B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : (B-1)*B^n+B^n = B^n*B := by
        rw [← Nat.succ_mul,show (B-1).succ=B by omega,Nat.mul_comm]
      rw [pow_succ,sum_range_succ,Nat.mul_add]
      omega
  omega

theorem mask_encode (w n : ℕ) : mask w n = encode (base w) n (fun _ => 2^w) := by
  have hw := guard_lt w
  have h : 1 < base w := lt_of_le_of_lt (Nat.one_le_pow w 2 (by decide)) hw
  rw [mask,geometric h,Nat.mul_div_cancel_left _ (by omega),encode,Nat.mul_comm,Finset.mul_sum]

end Packed
end Patterns.Weighted.AxisFlow
