import Patterns.AvoidSupport
import Patterns.AvoidFormula

/-! The exact support of the literal avoidance model depends only
on which of the two adjacent transitions is counted. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (w : Family)

theorem avoid_support (hz : w.z=0) (n k : ℕ) (hn : 1 ≤ n) :
    0 < w.words n k ↔ 2*k+(if w.base then 1 else 0) ≤ n := by
  rw [w.track_words n k hn,Avoid.track_support _ _ w.hp hz]
  simp only [model,total,offset]
  cases w.base <;> cases w.start <;> norm_num <;> omega

theorem avoid_interval (hz : w.z=0) (n : ℕ) (hn : 1 ≤ n) :
    IntervalRow (w.words n) := by
  intro i j k _ hjk hi hk
  rw [w.avoid_support hz n k hn] at hk
  rw [w.avoid_support hz n j hn]
  omega

theorem avoid_lc (hz : w.z=0) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hi : 0 < w.words n k) :
    w.words n (k-1)*w.words n (k+1) < w.words n k^2 := by
  have he := w.avoid_degree hz n k hn hk hi
  rw [gap,if_pos rfl] at he
  have ht : 0 < 1 - w.words n (k-1)*w.words n (k+1)/w.words n k^2 :=
    pos_of_mul_pos_right (zero_lt_one.trans he) (by positivity)
  exact (div_lt_one (pow_pos hi _)).mp (sub_pos.mp ht)

end Patterns.Weighted.Family
