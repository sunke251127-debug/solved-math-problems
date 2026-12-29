import Patterns.AxisFlowTripleMoment

/-!
# Summing the fixed-dimer bounds

The only nonzero summands have at most j dimers.
Truncation at exactly j now gives both bounds without
an error for the tail.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem triple_truncate (hb : b ≤ 1) (hn : n=s+r+j) (hm : j ≤ m) (z : ℝ) :
    series 3 b s n r b m z =
      ∑ i ∈ range (j+1), z^i*term 3 b s n r i b := by
  symm
  unfold series
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro i _ hi
  have hl : j < i := by simpa using hi
  have he : n < s+r+(3-2)*i := by omega
  rw [term_below (by decide : 2 ≤ 3) hb he,mul_zero]

theorem triple_series (hb : b ≤ 1) (hn : n=s+r+j) (hz : 0 ≤ z)
    (hu : u+2*j+1 ≤ r) (hv : 2*u+2*j+1 ≤ s+r)
    (ha : r ≤ v) (hc : n ≤ 2*v) :
    ((z+2)*u)^j ≤ (j.factorial:ℝ)*series 3 b s n r b (r/2) z ∧
    (j.factorial:ℝ)*series 3 b s n r b (r/2) z ≤ ((z+2)*v)^j := by
  rw [triple_truncate hb hn (by omega),mul_sum,← triple_moment,← triple_moment]
  constructor
  · apply sum_le_sum
    intro i hi
    exact triple_moment_low hz hb (Nat.le_of_lt_succ (mem_range.mp hi)) hu hv hn
  apply sum_le_sum
  intro i hi
  exact triple_moment_high hz hb (Nat.le_of_lt_succ (mem_range.mp hi)) (by omega) ha hc hn

end Patterns.Weighted.AxisFlow
