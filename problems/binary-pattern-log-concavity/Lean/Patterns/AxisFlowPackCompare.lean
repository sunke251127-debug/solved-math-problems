import Patterns.AxisFlowPackBit

/-!
# Checking all coefficients in one comparison

Each digit is biased by 2^w before subtraction.
The two upper bounds ensure that neither a carry
nor a borrow can change a neighboring digit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {B n i w a b : ℕ} {f g : ℕ → ℕ}

def check (w n a b : ℕ) : Bool :=
  ((a+mask w n-b) &&& mask w n) == mask w n

theorem biased (hg : ∀ j < n, g j < 2^w) (f : ℕ → ℕ) :
    encode (base w) n f+mask w n-encode (base w) n g =
      encode (base w) n (fun i => f i+2^w-g i) := by
  have hh : encode (base w) n f+mask w n =
      encode (base w) n (fun i => f i+2^w-g i)+encode (base w) n g := by
    rw [mask_encode]
    unfold encode
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hg i (mem_range.mp hi)
    rw [← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [hh,Nat.add_sub_cancel]

theorem compare_digits (hf : ∀ j < n, f j < 2^w) (hg : ∀ j < n, g j < 2^w)
    (ht : check w n (encode (base w) n f) (encode (base w) n g) = true)
    (hi : i < n) : g i ≤ f i := by
  have he : ∀ j < n, f j+2^w-g j < base w := by
    intro j hj
    have := hf j hj
    rw [base_eq]
    omega
  rw [check,beq_iff_eq,biased hg] at ht
  have hh := above_guard (f:=fun j => f j+2^w-g j) he ht hi
  change 2^w ≤ f i+2^w-g i at hh
  have := hg i hi
  omega

end Packed
end Patterns.Weighted.AxisFlow
