import Patterns.AxisFlowPackGroups

/-!
# A polynomial with a verifiable integer evaluation

The witness records a finite expansion, its value at real points,
its integer evaluation at every layout, and bounds on its mass and
degrees. The decision procedure will inspect only integer data.
The finite expansion lives entirely in the proof field.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

structure Term where
  value : FourVars → ℝ
  code : ℕ → Powers → ℤ
  mass : ℕ
  degree : Powers
  valid :
    ∃ (α : Type) (_ : Fintype α) (e : α → Powers) (c : α → ℤ),
      (∀ a, e a ≤ degree) ∧ (∑ a, (c a).natAbs) ≤ mass ∧
      (∀ k d, code k d = ∑ a, (base k:ℤ)^index d (e a) * c a) ∧
      (∀ x, value x = ∑ a, monomial x (e a) * (c a:ℝ))

def Term.verified (p : Term) (k : ℕ) : Prop :=
  p.mass < 2^k ∧ signedCheck k (index p.degree p.degree + 1) (p.code k p.degree)

instance (p : Term) (k : ℕ) : Decidable (p.verified k) := by
  unfold Term.verified
  infer_instance

theorem Term.nonneg (p : Term) {k : ℕ} (h : p.verified k)
    {x : FourVars} (hx : 0 ≤ x) : 0 ≤ p.value x := by
  obtain ⟨α,_,e,c,hd,hm,hb,hv⟩ := p.valid
  let d := p.degree
  let m := index d d + 1
  let r (a : α) := index d (e a)
  have hr : ∀ a, r a < m := fun a => Nat.lt_succ_of_le (index_le (hd a) d)
  have hu : ∀ i < m, (coefficient r c i).natAbs < 2^k := fun i _ =>
    (coefficient_bound r c i).trans_lt (hm.trans_lt h.1)
  have ha : p.code k d = ∑ i ∈ range m, (base k:ℤ)^i*coefficient r c i := by
    rw [hb]
    simpa only [Int.cast_id] using regroup r c hr (fun i => (base k:ℤ)^i)
  have hf := regroup r c hr (fun i => monomial x (unpack d i))
  have he (a : α) : unpack d (r a) = e a := unpack_index (hd a)
  simp only [he] at hf
  rw [hv,hf]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (monomial_nonneg hx _)
    (Int.cast_nonneg (checked_nonneg _ hu ha h.2 (mem_range.mp hi)))

end Packed

end Patterns.Weighted.AxisFlow
