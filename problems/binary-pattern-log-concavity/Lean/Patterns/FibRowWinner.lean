import Patterns.FibRowBase
import Patterns.FibRowLow
import Patterns.FibThreshold

/-! The exact minimum of an individual original row for cutoffs 1 to 11. -/

namespace Patterns.FibRow

theorem odd_wins (n j k : ℕ) (hn : 1 ≤ n) (ho : j%2=1) (hj : j ≤ 11)
    (hk : j < k) (hs : k ≤ (2*n-2)/3) : scaledGap n j < scaledGap n k := by
  suffices aux : ∀ m j : ℕ, j+m=11 → j%2=1 → j < k → scaledGap n j < scaledGap n k from
    aux (11-j) j (by omega) ho hk
  clear ho hj hk
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j hj ho hk
    by_cases h₁ : j=11 ∧ 32 ≤ k
    · rw [h₁.1]
      exact large n k h₁.2 hs
    by_cases h₂ : k ≤ j+2 ∨ j=11 ∧ k < 32
    · exact (compare n j k hn (by omega) hs).1 (step n j k ho (by omega) hk h₂ hn hs)
    have h₃ := (compare n j (j+2) hn (by omega) (by omega)).1
      (step n j (j+2) ho (by omega) (by omega) (.inl le_rfl) hn (by omega))
    exact h₃.trans (ih (m-2) (by omega) (j+2) (by omega) (by omega) (by omega))

/-- Strict comparison with every other supported score of this row. -/
def Winner (n K j : ℕ) : Prop :=
  K ≤ j ∧ j ≤ (2*n-2)/3 ∧
    ∀ k : ℕ, K ≤ k → k ≤ (2*n-2)/3 → k ≠ j → scaledGap n j < scaledGap n k

theorem finite_winner {K N : ℕ} (h : Transition K N) (n : ℕ) (hn : 1 ≤ n)
    (hs : K ≤ (2*n-2)/3) : Winner n K (if n < N then K else K+1) := by
  have he : (K+1)%2=1 ∧ K+1 ≤ 11 ∧ K+1 ≤ (2*N-2)/3 := by
    unfold Transition at h
    omega
  split
  · rename_i hlt
    refine ⟨le_rfl,hs,?_⟩
    intro k hk hv hne
    have hs' : K+1 ≤ (2*n-2)/3 := by omega
    have h₁ := (compare n K (K+1) hn hs hs').1 ((switch_sign h n hs').1.mpr hlt)
    rcases (show k=K+1 ∨ K+1 < k by omega) with rfl|hl
    · exact h₁
    exact h₁.trans (odd_wins n (K+1) k hn he.1 he.2.1 hl hv)
  · have hs' : K+1 ≤ (2*n-2)/3 := by omega
    refine ⟨by omega,hs',?_⟩
    intro k hk hv hne
    rcases (show k=K ∨ K+1 < k by omega) with rfl|hl
    · exact (compare n _ _ hn hs hs').2 ((switch_sign h n hs').2.mpr (by omega))
    exact odd_wins n (K+1) k hn he.1 he.2.1 hl hv

end Patterns.FibRow
