import Patterns.AxisFlowTailEdge

/-!
# The total share at smaller widths

At the higher score ceiling the elementary
one-tile estimate suffices. This removes the
use of a lower bound on the width in the
estimate on the short arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_load_small (hp : 2 ≤ p) (hx : 0 < x) (hy : x < 1) (hz : 0 < z)
    (hr : (10:ℝ)^40 ≤ R) (ht : z ≤ 6000000000000*R) :
    100000 ≤ R*Density.share p x z ∧ R ≤ 10^15*(R*Density.share p x z)^2 := by
  have hh := far_share hp hx hy hz
  have he := mul_le_of_le_one_right (by positivity : 0 ≤ 4*z)
    (pow_le_one₀ hx.le hy.le (n:=p-2))
  have hf : 4*z*x^(p-2)+1 ≤ 10^15*R := by linarith only [he,ht,hr]
  have hm : 1 ≤ 10^15*R*Density.share p x z^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hf (sq_nonneg (Density.share p x z))]
  have hu : 0 ≤ R := by linarith only [hr]
  have hv : R ≤ 10^15*(R*Density.share p x z)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hm hu]
  refine ⟨?_,hv⟩
  apply le_of_sq_le_sq _ (mul_nonneg hu
    (Density.share_bounds (show 0 < p by omega) hx hy hz).1.le)
  linarith only [hr,hv]

theorem SaddleAt.six (h : SaddleAt c z x) (hp : 6 ≤ c.p)
    (hu : c.p ≤ 54) (hk : 10^40 ≤ c.k) (hz : 0 < z) (ht : z ≤ 60000000000*c.k)
    (hg : c.gap z ≤ 1) : spaced c z x 10000000000000 3000000000000 := by
  have hn : 2*c.k+10000000000000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (tail_edge hp hk hz.le ht hh)
  have hr : 3000000000000 < (slotsAt c:ℝ)*x :=
    lt_of_not_ge fun hh => hn.not_ge (h.tail_edge_length hp hu hk hz ht hh)
  exact ⟨hn,hr,hr.trans_le (h.radius_spread hz)⟩

end Patterns.Weighted.AxisFlow
