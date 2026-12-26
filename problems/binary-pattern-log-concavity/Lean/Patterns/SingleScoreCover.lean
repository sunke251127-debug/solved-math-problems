import Patterns.SingleScoreSigns

/-!
# The length regions cover every visible score-one center

Once n ≥ p+2, the first truncated shift is positive even in the
two directions that subtract one from the length.
-/

noncomputable section
namespace Patterns.Weighted.SingleScore
open First

variable {p n : ℕ} {z e : ℝ}

theorem asc (hp : 1 ≤ p) (hn : p < n) (hz : 0 ≤ z) (he : e = 0 ∨ e = 1) :
    0 < ascending p n (n-p:ℕ) (n-2*p:ℕ) z e := by
  by_cases ht : n ≤ 2*p
  · convert asc_short (x:=(n-p-1:ℕ)) (y:=(2*p-n:ℕ)) (by positivity) (by positivity)
      hz he using 2 <;> norm_cast <;> omega
  convert asc_long (x:=(n-2*p:ℕ)) (y:=(p-1:ℕ)) (by positivity) (by positivity)
    hz he using 2 <;> norm_cast <;> omega

theorem desc (hp : 1 ≤ p) (hn : p+2 ≤ n) (hz : 0 ≤ z) :
    0 < right p n (n-p:ℕ) (n-2*p:ℕ) z := by
  rcases hp.eq_or_lt with h|h
  · subst p
    convert desc_three (x:=(n-3:ℕ)) (by positivity) hz using 2 <;> norm_cast <;> omega
  rw [Nat.mul_comm 2 p]
  exact right_sign p n z h (by omega) hz

theorem opp (hp : 1 ≤ p) (hn : p < n) (hz : 0 ≤ z) :
    0 < opposite p n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) z := by
  by_cases ht : n ≤ 2*p
  · convert opp_short (x:=(n-p-1:ℕ)) (y:=(2*p-n:ℕ)) (by positivity) (by positivity)
      hz using 2 <;> norm_cast <;> omega
  by_cases hu : n < 3*p
  · convert opp_middle (x:=(n-2*p:ℕ)) (y:=(3*p-n-1:ℕ)) (by positivity) (by positivity)
      hz using 2 <;> norm_cast <;> omega
  convert opp_long (x:=(n-3*p:ℕ)) (y:=(p-1:ℕ)) (by positivity) (by positivity)
    hz using 2 <;> norm_cast <;> omega

end Patterns.Weighted.SingleScore
