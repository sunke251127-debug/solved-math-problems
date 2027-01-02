import Patterns.AxisFlowLooseProduct

/-!
# A uniform bound on the ratio of three consecutive columns

The central column can be arbitrarily close
to its support boundary. The leading constant
is independent of length, width and score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_ratio (hp : 1 ≤ P) (hw : P ≤ c.p)
    (hl : 6 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 ≤
      2784+152/5*(z/(P:ℝ)^2/(c.k:ℝ)^2) := by
  have ht := short_quotient (A:=c.row z (c.k-1)*c.row z (c.k+1)/16)
    (B:=c.row z c.k) hp hw c.hk hz (by linarith only [loose_product hl hk hz])
  rw [div_right_comm] at ht
  linarith only [ht]

theorem loose_gap (hp : 1 ≤ P) (hw : P ≤ c.p)
    (hl : 6 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    ((c.k:ℝ)+1)*(1-(2784+152/5*(z/(P:ℝ)^2/(c.k:ℝ)^2))) ≤ c.gap z := by
  unfold Center.gap
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (loose_ratio hp hw hl hk hz) 1) (by positivity)

end Patterns.Weighted.AxisFlow
