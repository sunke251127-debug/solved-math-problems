import Patterns.DimerSignLevels

/-!
# Unimodality from a two-index ratio comparison

One descent forces all later steps to be nonincreasing.
This avoids a division by a multiplicity that might vanish.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

theorem along {f : ℤ → ℕ} {l r : ℤ} (h : l ≤ r)
    (hstep : ∀ i : ℤ, l ≤ i → i < r → f i ≤ f (i+1)) : f l ≤ f r := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r=l+n := ⟨(r-l).toNat,by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih fun i hi hi' => hstep i hi (by omega)
    have hu := hstep (l+n) (by omega) (by omega)
    rw [show l+(n.succ:ℤ)=l+n+1 by omega]
    exact hh.trans hu

theorem peaks {U : ℤ → ℕ}
    (hc : ∀ i j : ℤ, i ≤ j → U i * U (j+1) ≤ U (i+1) * U j) : Peaks U := by
  intro l m r hl hr
  by_cases h : ∀ i : ℤ, l ≤ i → i < m → U i ≤ U (i+1)
  · exact (min_le_left _ _).trans (along hl h)
  have he : ∃ i, l ≤ i ∧ i < m ∧ U (i+1) < U i := by
    by_contra hh
    exact h fun i ha hb => le_of_not_gt fun ht => hh ⟨i,ha,hb,ht⟩
  obtain ⟨i,_,hi,hu⟩ := he
  have hw : U r ≤ U m := by
    have ht : (fun j : ℤ => U (-j)) (-r) ≤ (fun j : ℤ => U (-j)) (-m) := by
      apply along (f:=fun j => U (-j)) (l:=-r) (r:=-m) (by omega)
      intro j _ hj
      dsimp only
      rw [show -j=-(j+1)+1 by omega]
      apply le_of_mul_le_mul_left _ (lt_of_le_of_lt (Nat.zero_le _) hu)
      exact (hc i (-(j+1)) (by omega)).trans (Nat.mul_le_mul_right _ hu.le)
    simpa only [neg_neg] using ht
  exact (min_le_right _ _).trans hw

end Patterns.Weighted.DimerSign
