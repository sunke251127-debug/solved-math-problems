import Patterns.LocalSplit
import Patterns.LocalFinite
import Mathlib.Order.Interval.Finset.Nat

/-!
# A quartic bound on the number of algebraic candidates

There are at most 8 N³ distinct tests after identifying the splits.
Each contributes at most 3(2N+1) nonnegative contacts. These bounds
count tests and candidate weights, not arithmetic operations.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set

variable {P K N : ℕ} {U : ℝ}

theorem test_count (P K N : ℕ) : (tests P K N).ncard ≤ 8*N^3 := by
  let keys := (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 (2*N))))
  let key (c : Center) := (c.base,c.start,c.a,c.n,c.k)
  have hl : keys.card = 8*N^3 := by
    simp [keys]
    ring
  rw [ncard_eq_toFinset_card _ (tests_finite P K N),← hl]
  apply Finset.card_le_card_of_injOn key
  · intro c hc
    obtain ⟨⟨_,hn,hp,hk⟩,hb⟩ := (tests_finite P K N).mem_toFinset.mp hc
    have hp' := c.hp
    unfold Center.p at hp
    simp only [keys,key,Finset.mem_coe,Finset.mem_product,Finset.mem_univ,Finset.mem_Icc,
      true_and]
    exact ⟨⟨by omega,by omega⟩,⟨c.hn,hn⟩,c.hk,by omega⟩
  intro c hc d hd he
  have hb : c.b = d.b := ((tests_finite P K N).mem_toFinset.mp hc).2.trans
    ((tests_finite P K N).mem_toFinset.mp hd).2.symm
  cases c
  cases d
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
  cases hb
  rfl

theorem cuts_sum (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    (cuts P K N).ncard ≤ ∑ c ∈ (tests_finite P K N).toFinset, 3*(c.k+1) := by
  classical
  let s := (tests_finite P K N).toFinset
  let a := fun c => (contact_finite hp hk c).toFinset
  have he : cuts P K N = ↑(s.biUnion a) := by
    ext z
    rw [cuts_iff hp hk,Finset.mem_coe,Finset.mem_biUnion]
    simp only [s,a,Finite.mem_toFinset,mem_setOf_eq]
  rw [he,ncard_coe_finset]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro c _
  simpa only [a,← ncard_eq_toFinset_card] using contact_bound hp hk c

theorem cuts_count (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    (cuts P K N).ncard ≤ 24*N^3*(2*N+1) := by
  have hb := test_count P K N
  rw [ncard_eq_toFinset_card _ (tests_finite P K N)] at hb
  refine (cuts_sum hp hk N).trans ?_
  calc
    _ ≤ ∑ _c ∈ (tests_finite P K N).toFinset, 3*(2*N+1) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨⟨_,hn,_,hs⟩,_⟩ := (tests_finite P K N).mem_toFinset.mp hc
      omega
    _ ≤ 8*N^3 * (3*(2*N+1)) := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem Table.return_count (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (returns (valid P K) ∩ Icc 0 U).ncard ≤ 24*N^3*(2*N+1) := by
  rw [← clipped_returns]
  exact (ncard_le_ncard (h.clipped hp hk) (cuts_finite hp hk N)).trans (cuts_count hp hk N)

end Patterns.Weighted.LocalAxis
