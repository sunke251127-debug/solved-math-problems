import Patterns.WeightedFamily
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Reading a coefficient in a large base

The formal certificate uses natural numbers only.
All digit bounds are explicit. In particular the
projection lemma makes no assumption about absence
of carries beyond the stated coefficient bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {B n i w a b : ℕ} {f g : ℕ → ℕ}

def encode (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*B^i

theorem encode_head (B n : ℕ) (f : ℕ → ℕ) :
    encode B (n+1) f = f 0+B*encode B n (fun i => f (i+1)) := by
  unfold encode
  rw [sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
  apply congrArg (f 0 + ·)
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem digit (hi : i < n) (hf : ∀ j < n, f j < B) :
    (encode B n f / B^i) % B = f i := by
  induction i generalizing n f with
  | zero =>
    obtain ⟨n,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    rw [encode_head,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 hi)]
  | succ i ih =>
    obtain ⟨n,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have h₀ := hf 0 (by omega)
    rw [encode_head,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt h₀,zero_add]
    exact ih (by omega : i < n) (f:=fun j => f (j+1)) (fun j hj => hf _ (by omega))

end Packed
end Patterns.Weighted.AxisFlow
