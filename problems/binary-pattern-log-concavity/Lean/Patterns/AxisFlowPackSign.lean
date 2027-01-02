import Patterns.AxisFlowPackBit
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Prod

/-!
# A sufficient mask test for integer coefficient signs

Add 2^k to each signed coefficient before inspecting any bits.
The strict bound on absolute values ensures that each result is a
digit. If every selected bit is one, every coefficient is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

variable {k n i : ℕ}

def signedCheck (k n : ℕ) (code : ℤ) : Prop :=
  ((code + (mask k n:ℤ)).toNat &&& mask k n) = mask k n

instance (k n : ℕ) (code : ℤ) : Decidable (signedCheck k n code) := by
  unfold signedCheck
  infer_instance

theorem signed_digits (c : ℕ → ℤ) (hc : ∀ i < n, (c i).natAbs < 2^k) :
    (∑ i ∈ range n, (base k:ℤ)^i*c i) + (mask k n:ℤ) =
      (encode (base k) n (fun i => (c i + ((2^k:ℕ):ℤ)).toNat) : ℤ) := by
  rw [mask_encode]
  simp only [encode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hh := hc i (mem_range.mp hi)
  have he : 0 ≤ c i + ((2^k:ℕ):ℤ) := by omega
  rw [Nat.cast_pow] at he
  rw [Int.toNat_of_nonneg he]
  ring

theorem checked_nonneg {code : ℤ} (c : ℕ → ℤ) (hc : ∀ i < n, (c i).natAbs < 2^k)
    (he : code = ∑ i ∈ range n, (base k:ℤ)^i*c i)
    (h : signedCheck k n code) (hi : i < n) : 0 ≤ c i := by
  let f (i : ℕ) := (c i + ((2^k:ℕ):ℤ)).toNat
  have hf : ∀ i < n, f i < base k := by
    intro j hj
    have hu := hc j hj
    unfold f base
    rw [pow_succ]
    omega
  have hh : (code + (mask k n:ℤ)).toNat = encode (base k) n f := by
    rw [he,signed_digits c hc,Int.toNat_natCast]
  unfold signedCheck at h
  rw [hh] at h
  have hl := above_guard hf h hi
  unfold f at hl
  have hh := hc i hi
  have hp : 0 < (2:ℕ)^k := by positivity
  omega

end Packed

end Patterns.Weighted.AxisFlow
