import Patterns.AxisFlowUnaryBoundary

/-!
# Uniform estimates relative to the first feasible term

The two starting orientations are bounded with
the same constants. We allow the leading binomial
to vanish when no feasible count is left.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_leading (hk : 1000000000000000000 ≤ k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hs : s ≤ k+2) (hr : k-1 ≤ r)
    (hb : b ≤ 1) (hd : r-b ≤ 2*d+6006) (hn : n+d=s+r) (hm : d ≤ m) :
    unaryLead z (r-b) d ≤ series 1 b s n r b m z ∧
    (1-1/5000)*series 1 b s n r b m z ≤ unaryLead z (r-b) d := by
  interval_cases b
  · rw [Nat.sub_zero,unary_series_zero]
    have hh : n+d=0+s+r := by omega
    have hu := unary_sum_upper hk hz ht hs (by omega : k-2 ≤ r) (by omega : r ≤ 2*d+6006) hh m
    have hv : 0 ≤ unarySum s n r 0 m z := sum_nonneg fun i _ => unary_nonneg hz _ _ _ _ _
    exact ⟨unary_sum_lower hz hh hm,by linarith only [hu,hv]⟩
  obtain _|r := r
  · omega
  rw [Nat.add_sub_cancel,unary_series_one]
  have hl : k-2 ≤ r := by omega
  have hj : r ≤ 2*d+6006 := by omega
  have hh : n+d=1+s+r := by omega
  have hv : 0 ≤ unarySum s n (r+1) 1 m z := sum_nonneg fun i _ => unary_nonneg hz _ _ _ _ _
  have hw : 0 ≤ unaryLead z r d := by unfold unaryLead; positivity
  refine ⟨(unary_sum_lower hz hh hm).trans (le_add_of_nonneg_left hv),?_⟩
  have hu := unary_sum_upper hk hz ht hs hl hj hh m
  have hy := unary_sum_upper hk hz ht hs (by omega : k-2 ≤ r+1)
    (by omega : r+1 ≤ 2*(d+1)+6006) (by omega : n+(d+1)=1+s+(r+1)) m
  linarith only [hu,hy,unary_extra hk hl hj hz ht,hw]

end Patterns.Weighted.AxisFlow
