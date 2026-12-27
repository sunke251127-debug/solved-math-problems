import FrontRecur
import Valence
import Table

/-! Finite bit masks and kernel-checkable operations. There is no fixed
width assumption. The semantics reads precisely the first m bits. -/
namespace Hex.Frontier
open Finset
variable {m : ℕ} {i j : Fin m} {a b : ℕ}

def decode (m a : ℕ) := univ.filter (fun i : Fin m => a.testBit i.val=true)
def omitMask (a b : ℕ) := a ^^^ (a &&& b)
def fullMask (m : ℕ) := 2^m-1
def pop (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pop a n+(if a.testBit n then 1 else 0)

@[simp] theorem at_bit : i ∈ decode m a ↔ a.testBit i.val=true := by simp [decode]
@[simp] theorem none_set (m) : decode m 0=∅ := by ext;simp
@[simp] theorem full_set (m) : decode m (fullMask m)=univ := by
  ext i
  simp [fullMask,i.isLt]
@[simp] theorem single_set (i : Fin m) : decode m (2^i.val)={i} := by
  ext j
  simp [Nat.testBit_two_pow,Fin.val_inj,eq_comm]

theorem union_bits (m a b) : decode m (a ||| b)=decode m a ∪ decode m b := by
  ext;simp
theorem inter_bits (m a b) : decode m (a &&& b)=decode m a ∩ decode m b := by
  ext;simp
theorem omit_bits (m a b) : decode m (omitMask a b)=decode m a \ decode m b := by
  ext i
  simp only [at_bit,mem_sdiff,omitMask,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

theorem le_bits (m) (x : a &&& b=a) : decode m a ⊆ decode m b := by
  have e := inter_bits m a b
  rw [x] at e
  exact e.subset.trans inter_subset_right

theorem sep_bits (m) (x : a &&& b=0) : Disjoint (decode m a) (decode m b) := by
  rw [disjoint_iff_inter_eq_empty,← inter_bits,x,none_set]

theorem pop_range (m a : ℕ) :
    pop a m=∑ i ∈ range m, if a.testBit i then 1 else (0:ℕ) := by
  induction m with
  | zero => simp [pop]
  | succ n ih => rw [pop,ih,sum_range_succ]

theorem pop_decode (m a : ℕ) : (decode m a).card=pop a m := by
  have g : (decode m a).image Fin.val=(range m).filter (fun i => a.testBit i=true) := by
    ext i
    rw [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,n,rfl⟩
      exact ⟨j.isLt,at_bit.mp n⟩
    · rintro ⟨x,y⟩
      exact ⟨⟨_,x⟩,at_bit.mpr y,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,g,Honey.count_sum,pop_range]

end Hex.Frontier
