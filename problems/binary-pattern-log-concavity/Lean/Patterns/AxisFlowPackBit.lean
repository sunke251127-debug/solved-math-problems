import Patterns.AxisFlowPackMask

/-!
# Projection of a guard bit

Every tested bit is the high bit of one digit.
The converse uses only the upper bound on a digit
and the value of that one bit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {B n i w a b : ℕ} {f g : ℕ → ℕ}

theorem projection (hi : i < n) (hf : ∀ j < n, f j < base w) :
    (encode (base w) n f).testBit (w+(w+1)*i) = (f i).testBit w := by
  have hh := congrArg (fun x : ℕ => x.testBit w) (digit hi hf)
  change ((encode (base w) n f / (2^(w+1))^i) % 2^(w+1)).testBit w = _ at hh
  rw [Nat.testBit_mod_two_pow,← pow_mul, Nat.testBit_div_two_pow] at hh
  simpa using hh

theorem guard_bit (w : ℕ) (hi : i < n) :
    (mask w n).testBit (w+(w+1)*i) = true := by
  rw [mask_encode,projection (f:=fun _ => 2^w) hi (fun _ _ => guard_lt w)]
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le_rfl (guard_lt w)

theorem above_guard (hf : ∀ j < n, f j < base w)
    (ht : (encode (base w) n f &&& mask w n) = mask w n) (hi : i < n) :
    2^w ≤ f i := by
  have hh := congrArg (fun x : ℕ => x.testBit (w+(w+1)*i)) ht
  simp only [Nat.testBit_and,guard_bit w hi,projection hi hf,Bool.and_true] at hh
  exact Nat.ge_two_pow_of_testBit hh

end Packed
end Patterns.Weighted.AxisFlow
