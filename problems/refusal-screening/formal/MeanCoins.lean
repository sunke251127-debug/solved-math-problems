import MeanExact
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

variable {R X : Type} [Fintype R] [Fintype X]

theorem average_coin [Nonempty X] (u : R → X → ℕ) (t : ℕ)
    (wt : R → ℝ) (nonneg : ∀ r, 0 ≤ wt r) (unit : ∑ r, wt r=1)
    (bound : ∀ r, Fintype.card X*t ≤ ∑ x, u r x) :
    ∃ x, (t:ℝ) ≤ ∑ r, wt r*(u r x:ℝ) := by
  have h : ∀ r, wt r*((Fintype.card X:ℝ)*t) ≤ ∑ x, wt r*(u r x:ℝ) := by
    intro r
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nonneg r)
    exact_mod_cast bound r
  have a := sum_le_sum (s:=univ) (fun r _ => h r)
  rw [← sum_mul,unit,one_mul,sum_comm] at a
  by_contra bad
  have c : ∀ x, ∑ r, wt r*(u r x:ℝ) < (t:ℝ) :=
    fun x => lt_of_not_ge (fun v => bad ⟨x,v⟩)
  have d := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => c x)
  rw [sum_const,card_univ,nsmul_eq_mul] at d
  exact (not_lt_of_ge a) d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j w : ℕ}

/-- Exact at each seed. With real weights this covers every finite
    distribution over legal deterministic two-round strategies. -/
theorem no_random_saving (hj : j ≤ Fintype.card ι)
    (wt : R → ℝ) (nonneg : ∀ r, 0 ≤ wt r) (unit : ∑ r, wt r=1)
    (A : R → Finset (Test ι))
    (B : ∀ r, (A r → Bool) → Finset (Test ι))
    (lim : ∀ r, (A r).card ≤ j)
    (legal_seed : ∀ r, ∃ q, two (A r) (B r) (2*Fintype.card ι+2+w) q) :
    ∃ z : State ι, ((Fintype.card ι+2^(Fintype.card ι-w-j) : ℕ):ℝ) ≤
      ∑ r, wt r * (((A r).card+((B r) (word (A r) z)).card : ℕ):ℝ) := by
  refine average_coin (fun r (z : State ι) => (A r).card+((B r) (word (A r) z)).card)
    _ wt nonneg unit ?_
  intro r
  obtain ⟨q,v⟩ := legal_seed r
  rw [state_count]
  exact uniform_lower hj (lim r) v

end Screening.TreeMean
