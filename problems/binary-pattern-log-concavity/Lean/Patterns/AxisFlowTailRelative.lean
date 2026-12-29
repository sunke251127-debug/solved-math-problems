import Patterns.AxisFlowTailBell

/-!
# A relative lower bound for actual high scores

The lower bound applies at a hypothetical low
point of the short rows. The comparison uses
the least density over all admissible widths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint LocalAxis Filter MeasureTheory

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

open scoped Real

theorem SaddlePoint.tail_test (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000)
    (hq : 0 ≤ q) (hl : q ≤ 1) (hu : q ≤ (1-1/12000)*Density.profile c.p x z) :
    q*scale 1 c.k < h.score := by
  by_contra! hg
  have he := (h.thin_exclude hr hk).le
  have hf := (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).2
  have ht := tail_integral he hf hq (h.tail_height hr hk hz) hu
    (h.focus_continuous (by omega) .before q)
    (fun _ ha hb => h.tail_point hr hk hz he hq hl ha hb .before)
  rw [← lt_div_iff₀ Real.pi_pos,h.focus_identity (by omega : 2 ≤ c.k),← h.drift_profile] at ht
  exact ht.not_ge (h.focus_test hr he (h.outer_small hr (by omega)) .before hq hl
    (h.focus_cap hr hq hl hg .before))

theorem SaddlePoint.tail_bulk (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000)
    (hp : 1 ≤ P) (hw : P ≤ c.p) :
    (1-1/12000)*bulk P z*scale 1 c.k < h.score := by
  have hv := bulk_pos hp h.weight
  have hc : (0:ℝ) ≤ 1-1/12000 := by norm_num
  apply h.tail_test hr hk hz (mul_nonneg hc hv.le)
  · exact (mul_le_of_le_one_left hv.le (by norm_num : (1:ℝ)-1/12000 ≤ 1)).trans
      (bulk_le_one hp h.weight)
  exact mul_le_mul_of_nonneg_left (bulk_le hp h.weight hw h.center.1) hc

end Patterns.Weighted.AxisFlow
