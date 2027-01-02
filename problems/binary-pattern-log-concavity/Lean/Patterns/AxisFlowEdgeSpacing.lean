import Patterns.AxisFlowEdgeSpread

/-!
# Three explicit distances from the support

The first two bounds are for bounded activity. The
third permits quadratic growth of the weight. The
conclusion records the original length, the scaled
radius and the total spread.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem SaddleAt.four (h : SaddleAt c z x) (hp : 4 ≤ c.p) (hu : c.p ≤ 54)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 1187800)
    (hg : c.gap z ≤ 1) : spaced c z x 4000 1300 := by
  have hn : 2*c.k+4000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_four hp hk hz.le ht hh)
  have hr : 1300 < (slotsAt c:ℝ)*x := by
    by_contra! hm
    have hl := h.compact_length hp hu hk hz ht hm (by norm_num)
    have ha : 2*(c.k:ℝ)+4000 < c.n := by exact_mod_cast hn
    linarith only [ha,hl]
  exact ⟨hn,hr,hr.trans_le (h.radius_spread hz)⟩

theorem SaddleAt.five (h : SaddleAt c z x) (hp : 5 ≤ c.p) (hu : c.p ≤ 54)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 1187800)
    (hg : c.gap z ≤ 1) : spaced c z x 10000000 3000000 := by
  have hn : 2*c.k+10000000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_five hp hk hz.le ht hh)
  have hr : 3000000 < (slotsAt c:ℝ)*x := by
    by_contra! hm
    have hl := h.compact_length (by omega) hu hk hz ht hm le_rfl
    have ha : 2*(c.k:ℝ)+10000000 < c.n := by exact_mod_cast hn
    linarith only [ha,hl]
  exact ⟨hn,hr,hr.trans_le (h.radius_spread hz)⟩

theorem SaddleAt.eighteen (h : SaddleAt c z x) (hp : 18 ≤ c.p) (hu : c.p ≤ 54)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 4*(c.k:ℝ)^2)
    (hg : c.gap z ≤ 1) : spaced c z x 10000000000000 3000000000000 := by
  have hn : 2*c.k+10000000000000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_quadratic hp hk hz.le ht hh)
  have hr : 3000000000000 < (slotsAt c:ℝ)*x :=
    lt_of_not_ge fun hh => hn.not_ge (h.remote_length hp hu hk hz ht hh)
  exact ⟨hn,hr,hr.trans_le (h.radius_spread hz)⟩

end Patterns.Weighted.AxisFlow
