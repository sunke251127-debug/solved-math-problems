import Patterns.FibRound
import Patterns.FibRowWinner

/-! The integer trace formula. Its analytic error estimate for large k
is not assumed here. We prove the rounding implication at every k and
verify the full finite-row rule up to cutoff eleven. -/

namespace Patterns.FibRow

def traceDen (k : ℕ) := 5*k^2+5*k+1

def lucas (m : ℕ) := Nat.fib m+2*Nat.fib (m-1)

def traceTerm (k : ℕ) :=
  (11*k+7)*lucas (2*k+6)+(15*k+13)*Nat.fib (2*k+6)

def polyB (k : ℕ) :=
  9325*k^5+28925*k^4+33890*k^3+18210*k^2+4312*k+316

def polyC (k : ℕ) :=
  2375*k^6+12500*k^5+21350*k^4+16375*k^3+6065*k^2+1415*k+272

def p (k : ℕ) := 95*traceDen k*traceTerm k+10*polyB k

def q (k : ℕ) := 2*polyC k

def den (k : ℕ) := 950*(traceDen k)^2

def switchLength (k : ℕ) := if k=2 then 26 else rounded (p k) (q k) (den k)

theorem switch_round (k n : ℕ) (hk : k ≠ 2) (hn : 1 ≤ n) (x : ℝ)
    (hx : |x-((p k:ℝ)-q k*Real.sqrt 5)/den k| <
      1/((den k:ℝ)*(2*(Nat.sqrt (5*(q k)^2):ℝ)+2))) :
    ((n:ℝ) < x ↔ n < switchLength k) ∧ (x < (n:ℝ) ↔ switchLength k ≤ n) := by
  rw [switchLength,if_neg hk]
  exact stable_round _ _ _ n (by unfold q polyC;positivity)
    (by unfold den traceDen;positivity) hn x hx

theorem small_switch (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 11) (he : k%2=0) :
    Transition k (switchLength k) := by
  rcases (show k=2 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Transition] <;> decide +kernel

/-- The unique minimizer on every nonempty row at cutoffs through eleven. -/
theorem original_row (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) (hU : K ≤ 11)
    (hs : K ≤ (2*n-2)/3) :
    Winner n K (if K%2=1 ∨ n < switchLength K then K else K+1) := by
  by_cases h : K%2=1
  · rw [if_pos (Or.inl h)]
    refine ⟨le_rfl,hs,?_⟩
    intro k hk hv hne
    exact odd_wins n K k hn h hU (by omega) hv
  simp only [h,false_or]
  exact finite_winner (small_switch K hK hU (by omega)) n hn hs

end Patterns.FibRow
