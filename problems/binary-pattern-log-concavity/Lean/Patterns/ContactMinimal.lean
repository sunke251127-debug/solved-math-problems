import Patterns.ContactCount
import Mathlib.FieldTheory.Minpoly.Field

/-!
# A lower bound on the length of a finite tie

For extras of length at least four, the degree of a contact weight
over the rationals is strictly smaller than the length of the word.
The score-dependent degree bound works for every orientation, also
when the extra has length three.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Polynomial Set

variable {P K : ℕ} {z : ℝ} {c : Center}

private theorem min_degree {p : ℚ[X]} (h : z ∈ p.rootSet ℝ) :
    (minpoly ℚ z).natDegree ≤ p.natDegree := by
  obtain ⟨hn,he⟩ := mem_rootSet.mp h
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z hn he)

theorem contact.degree (h : contact P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    (minpoly ℚ z).natDegree ≤ c.k + rowShift c + firstOddAtLeast K := by
  rcases h.roots hp hk hz with ha|hb
  · exact (min_degree ha).trans ((Law.wedge_degree (center_degree c) (flat_degree K)).trans
      (Nat.add_le_add_left (Nat.zero_le _) _))
  · exact (min_degree hb).trans (Law.wedge_degree (center_degree c)
      (odd_degree P (firstOddAtLeast K)))

theorem contact.length_degree (h : contact P K c z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hc : 2 ≤ c.p) : (minpoly ℚ z).natDegree < c.n := by
  have hh : c.three := by
    by_contra ht
    exact (c.strict_of_not_three hz hc ht).ne' h.2.2
  have hs : rowShift c ≤ if c.base then 1 else 0 := by
    unfold rowShift
    cases c.base <;> cases c.start <;> decide
  have hj := odd_le_succ K
  have hK := h.1.2
  unfold Center.three at hh
  exact (h.degree hp hk hz).trans_lt (by omega)

theorem strict_below_degree (hp : 2 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K)
    (hc : c.fits P K) (hi : 0 < c.row z c.k)
    (hn : c.n ≤ (minpoly ℚ z).natDegree) : reference P K z < c.gap z := by
  have hp' : 1 ≤ P := by omega
  refine ((valid_iff hp' hk hv.1).mp hv c hc hi).lt_of_ne ?_
  intro he
  have h : contact P K c z := ⟨hc,hi,he.symm⟩
  exact (h.length_degree hp' hk hv.1 (hp.trans hc.1)).not_ge hn

end Patterns.Weighted.Joint
