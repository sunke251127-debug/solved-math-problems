import Patterns.AxisFlowPackIndex

/-!
# Grouping signed terms by the index of their exponents

Rearrange a finite family into one coefficient for each index.
The total absolute mass of the original family bounds each such
coefficient. Both statements allow repeated exponents.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

variable {α : Type} [Fintype α]

def coefficient (p : α → ℕ) (c : α → ℤ) (i : ℕ) : ℤ :=
  ∑ a, if p a=i then c a else 0

theorem coefficient_bound (p : α → ℕ) (c : α → ℤ) (i : ℕ) :
    (coefficient p c i).natAbs ≤ ∑ a, (c a).natAbs := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,Nat.cast_sum,coefficient]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro a _
  rw [Int.natCast_natAbs]
  split
  · exact le_rfl
  · simp

theorem regroup {n : ℕ} (p : α → ℕ) (c : α → ℤ) (hp : ∀ a, p a < n)
    {R : Type} [CommRing R] (f : ℕ → R) :
    (∑ a, f (p a) * (c a : R)) =
      ∑ i ∈ range n, f i * (coefficient p c i : R) := by
  simp only [coefficient,Int.cast_sum,mul_sum]
  rw [sum_comm (s:=range n)]
  apply sum_congr rfl
  intro a _
  simp only [Int.cast_ite,Int.cast_zero,mul_ite,mul_zero]
  rw [sum_ite_eq,if_pos (mem_range.mpr (hp a))]

theorem powers_add_bound {a b c d : Powers} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a+c ≤ b+d :=
  ⟨Nat.add_le_add h₁.1 h₂.1,Nat.add_le_add h₁.2.1 h₂.2.1,
    Nat.add_le_add h₁.2.2.1 h₂.2.2.1,Nat.add_le_add h₁.2.2.2 h₂.2.2.2⟩

end Packed

end Patterns.Weighted.AxisFlow
