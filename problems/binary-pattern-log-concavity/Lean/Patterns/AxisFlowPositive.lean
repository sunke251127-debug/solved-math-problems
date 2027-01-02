import Patterns.AxisFlowFirst
import Patterns.AxisFlowShares

/-!
# Positive contribution at some strictly shorter length

The derivative agrees with the finite sum of differentiated
coefficients. Its first term alone suffices to see positivity.
The same positive mass is then recovered by the length sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand Joint Finset Filter Topology

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem row_prime (c : Center) (k : ℕ) (hz : 0 < z) :
    raw c k 1 z / z =
      ∑ i ∈ range ((k+rowShift c)/2+1),
        ((i:ℝ)*z^(i-1))*Space.coeff c k i := by
  let M := (k+rowShift c)/2
  have ha : HasDerivAt (fun x => ∑ i ∈ range (M+1), x^i*Space.coeff c k i)
      (∑ i ∈ range (M+1), ((i:ℝ)*z^(i-1))*Space.coeff c k i) z :=
    HasDerivAt.fun_sum (A:=fun i x => x^i*Space.coeff c k i) fun i _ =>
      (hasDerivAt_pow i z).mul_const _
  apply (row_deriv c k hz).unique
  apply ha.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact (Space.literal c (show 0 < y from hy).le k M le_rfl).symm

theorem positive (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z ≤ reference P K z) :
    0 < raw c c.k 1 z / z := by
  have ht := (length hp hk hz.le hc hl hg).1
  have he := first_hit hp hk hz.le hc hl hg
  rw [row_prime c c.k hz]
  apply sum_pos'
  · intro i _
    exact mul_nonneg (by positivity) (Space.term_nn _ _ _ _ _ _ _)
  refine ⟨1,mem_range.mpr (by omega),?_⟩
  simpa using he

theorem shorter_witness (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z ≤ reference P K z) :
    ∃ l < steps c, 1 ≤ lengthAt c l ∧ lengthAt c l+c.p ≤ c.n ∧
      0 < atLength singles c (lengthAt c l) (c.k-1) z := by
  have ht := positive hp hk hz hc hl hg
  have hh : 0 < total c (c.k-1) z := by
    rw [total_eq c _ hz,Nat.sub_add_cancel c.hk]
    exact ht
  by_contra! he
  apply hh.not_ge
  exact sum_nonpos fun i hi => he i (mem_range.mp hi)
    (shorter (mem_range.mp hi)).1 (shorter (mem_range.mp hi)).2

end Patterns.Weighted.AxisFlow
