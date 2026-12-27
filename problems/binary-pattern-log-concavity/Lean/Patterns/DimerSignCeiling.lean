import Patterns.DimerSignSlope

/-!
# Best candidate rate above a score cutoff

The first odd row maximizes the slope at every fixed slack.
At row one the upper endpoint is approached only as the slack
tends to infinity. At later rows the best slack is finite.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis

variable {K r : ℕ} {c : Center} {z : ℝ}

def cap (K : ℕ) : ℝ := if K ≤ 1 then 4/3 else ThreeBit.top (firstOddAtLeast K)

theorem slope_one (d : ℕ) :
    ThreeBit.slope 1 d = 4/3 - 8/(3*((d:ℝ)+2)*(d+3)) := by
  unfold ThreeBit.slope
  push_cast
  field_simp
  <;> ring

theorem cap_pos (K : ℕ) : 0 < cap K := by
  rw [cap]
  split
  · norm_num
  exact ThreeBit.positive _ _

theorem slope_cap (hk : K ≤ r) (ho : r%2=1) (d : ℕ) :
    ThreeBit.slope r d ≤ cap K := by
  have hle : ∀ i, i ≤ r → ThreeBit.slope r d ≤ ThreeBit.slope i d := by
    intro i hi
    rcases hi.eq_or_lt with rfl|h
    · exact le_rfl
    exact (ThreeBit.lower_index h d).le
  rw [cap]
  split
  next h =>
    apply (hle 1 (by omega)).trans
    rw [slope_one]
    exact sub_le_self _ (by positivity)
  next h =>
    have he := firstOddAtLeast_odd K
    have hl := le_firstOddAtLeast K
    exact (hle _ (firstOddAtLeast_le_of_odd hk ho)).trans
      (ThreeBit.ceiling (by omega) he d)

theorem cap_bound (hp : c.p=1) (hk : K ≤ c.k) (hz : 0 < z) :
    Excess.loss c z < cap K := by
  rcases slope_or_negative hp hz with h|⟨ho,d,h⟩
  · exact h.trans (cap_pos K)
  have hr : K ≤ Excess.R c c.k := hk.trans (Nat.le_add_right _ _)
  exact h.trans_le (slope_cap hr ho d)

theorem cap_value (hk : 2 ≤ K) :
    cap K = if firstOddAtLeast K=3 then 24/25 else
      2*((firstOddAtLeast K:ℝ)+4)/(3*((firstOddAtLeast K:ℝ)+2)) := by
  rw [cap,if_neg (by omega : ¬K ≤ 1),ThreeBit.exact_value]

end Patterns.Weighted.DimerSign
