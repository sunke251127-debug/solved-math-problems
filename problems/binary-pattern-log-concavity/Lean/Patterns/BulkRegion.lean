import Patterns.PeakWindow
import Patterns.LowRoot
import Patterns.FiniteAxisOrder

/-!
# Parameter tests for separation on the entire positive axis

Any odd j ≥ K, j ≥ 89 can be used. In particular j = 89 works
for all K ≤ 89. For small P one may take substantially larger j.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted Weighted.Low Weighted.Family

def Region (P K : ℕ) : Prop :=
  ∃ j : ℕ, j%2 = 1 ∧ K ≤ j ∧ 89 ≤ j ∧
    (((j:ℝ)+1)*P)^2 ≤ 112.5*Peak.improved P

variable {P K j : ℕ}

theorem Region.of_integer (hj : j%2 = 1) (h : K ≤ j) (h' : 89 ≤ j)
    (ht : (j+1)*P ≤ max 11556 (90*(P+35))) : Region P K := by
  refine ⟨j,hj,h,h',?_⟩
  have hn : 0 ≤ ((j:ℝ)+1)*P :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) (Nat.cast_nonneg P)
  rcases le_max_iff.mp ht with hi|hi
  · have hh : ((j:ℝ)+1)*P ≤ 11556 := by exact_mod_cast hi
    linarith only [Peak.universal P,pow_le_pow_left₀ hn hh 2]
  · have hh : ((j:ℝ)+1)*P ≤ 90*(P+35) := by exact_mod_cast hi
    linarith only [rational P,show window P ≤ Peak.improved P from le_max_left _ _,pow_le_pow_left₀ hn hh 2]

theorem Region.low (P : ℕ) (hk : K ≤ 89) : Region P K := by
  apply Region.of_integer (j := 89) (by decide) hk le_rfl
  omega

theorem Region.test (ht : (firstOddAtLeast K + 1)*P ≤ max 11556 (90*(P+35))) :
    Region P K := by
  rcases le_total K 89 with hk|hk
  · exact .low P hk
  exact .of_integer (firstOddAtLeast_odd K) (le_firstOddAtLeast K)
    (hk.trans (le_firstOddAtLeast K)) ht

theorem Region.small (ht : (K+2)*P ≤ 11556) : Region P K := by
  apply Region.test
  have hh : firstOddAtLeast K ≤ K+1 := by unfold firstOddAtLeast; split <;> omega
  exact le_max_of_le_left ((Nat.mul_le_mul_right P (by omega)).trans ht)

end Patterns.Density.Barrier
