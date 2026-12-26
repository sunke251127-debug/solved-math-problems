import Patterns.ContactFinite

/-!
# A bound on the number of contact weights

The reference has a flat branch and an odd branch of degree j.
The two cross-products have degrees at most r and r+j, respectively,
where r is k or k+1 depending on the orientation. A weight where
both branches are active counts only once.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Polynomial Set

theorem tiling_degree (P j : ℕ) : 2 * (tiling P j).natDegree ≤ j := by
  have hx : (ratioX P).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [tiling]
    | j+2 =>
      rw [tiling]
      have hm : (ratioX P * tiling P j).natDegree ≤ 1 + (tiling P j).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right hx _)
      have h₀ := ih j (by omega)
      have h₁ := ih (j+1) (by omega)
      have h₂ := natDegree_add_le (tiling P (j+1)) (ratioX P * tiling P j)
      omega

theorem odd_degree (P j : ℕ) :
    (oddLaw P j).num.natDegree ≤ j ∧ (oddLaw P j).den.natDegree ≤ j := by
  have ht : (tiling P j ^ 2).natDegree ≤ j := by
    rw [natDegree_pow]
    exact tiling_degree P j
  have hx : (ratioX P).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hz : (ratioX P ^ j).natDegree ≤ j := by
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left j hx).trans (by simp)
  have ha : ((j:ℚ[X])+1).natDegree ≤ 0 := (flat_degree j).1
  have hb : ((j:ℚ[X])+1+1).natDegree ≤ 0 := (flat_degree j).2
  have hm : (((j:ℚ[X])+1)*ratioX P ^ j).natDegree ≤ j :=
    natDegree_mul_le.trans ((Nat.add_le_add ha hz).trans (by simp))
  exact ⟨natDegree_mul_le.trans ((Nat.add_le_add ha
    ((natDegree_sub_le _ _).trans (max_le ht hm))).trans (by simp)),
    natDegree_mul_le.trans ((Nat.add_le_add hb ht).trans (by simp))⟩

theorem Law.wedge_degree {f g : Law} {r s : ℕ}
    (hf : f.num.natDegree ≤ r ∧ f.den.natDegree ≤ r)
    (hg : g.num.natDegree ≤ s ∧ g.den.natDegree ≤ s) :
    (f.wedge g).natDegree ≤ r+s :=
  (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hf.1 hg.2))
    (natDegree_mul_le.trans ((Nat.add_le_add hg.1 hf.2).trans (Nat.add_comm _ _).le)))

theorem contact_count {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (c : Center) :
    {z : ℝ | 0 ≤ z ∧ contact P K c z}.ncard ≤ 2*(c.k + rowShift c) + firstOddAtLeast K := by
  let a := (centerLaw c).wedge (flatLaw K)
  let b := (centerLaw c).wedge (oddLaw P (firstOddAtLeast K))
  have hf : (contactRoots P K c).Finite := (rootSet_finite _ _).union (rootSet_finite _ _)
  have ha := Law.wedge_degree (center_degree c) (flat_degree K)
  have hb := Law.wedge_degree (center_degree c) (odd_degree P (firstOddAtLeast K))
  refine le_trans (ncard_le_ncard (fun z h => h.2.roots hp hk h.1) hf) ?_
  apply (ncard_union_le (a.rootSet ℝ) (b.rootSet ℝ)).trans
  have h₁ := (ncard_rootSet_le a ℝ).trans ha
  have h₂ := (ncard_rootSet_le b ℝ).trans hb
  omega

theorem contact_bound {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (c : Center) :
    {z : ℝ | 0 ≤ z ∧ contact P K c z}.ncard ≤ 3*(c.k+1) := by
  by_cases hc : c.fits P K
  · have hs : rowShift c ≤ 1 := by unfold rowShift; split <;> decide
    have := odd_le_succ K
    have := hc.2
    exact (contact_count hp hk c).trans (by omega)
  · have he : {z : ℝ | 0 ≤ z ∧ contact P K c z} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hc h.2.1
    simp [he]

end Patterns.Weighted.Joint
