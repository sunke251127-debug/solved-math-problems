import Patterns.AxisBandOrder
import Patterns.AxisBandCurvature

/-!
# Contact tests stated entirely in terms of hit counts

At a contact the positive factor in the slope is known from
the score and the reference. Recoveries and departures impose
opposite inequalities on the second differences of the means.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Low

variable {P K J : ℕ} {c i m : Center} {s : Side} {u v z : ℝ}

theorem fall_eq (hz : 0 < z) (h : Supported c z) : fall c.gap z = tilt c z := by
  rw [fall,tilt,(gap_deriv hz h).deriv,neg_div,neg_neg,div_mul_cancel₀ _ hz.ne']

theorem Edge.rows (h : Edge P K J s z c) : Supported c z := by
  have hc := h.2.2.2.1.1
  exact supported h.1.1 hc.2.1 hc.2.2.le

theorem Edge.value (h : Edge P K J s z c) :
    multiple c z = (c.k:ℝ)+1 - reference P K z := by
  rw [multiple,h.2.2.2.1.1.2.2]

theorem Edge.fall_at (h : Edge P K J s z c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    fall c.gap z = ((c.k:ℝ)+1 - reference P K z) * bend c z := by
  rw [fall_eq (zero_lt_one.trans (h.arithmetic hp hk).2) h.rows,tilt,h.value]

theorem Edge.departure (h : Edge P K J .right z c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    2 * mean c c.k z ≤ mean c (c.k-1) z + mean c (c.k+1) z := by
  have hz := zero_lt_one.trans (h.arithmetic hp hk).2
  have he := h.right_bound hp hz
  rw [fall_eq hz h.rows,tilt] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he h.rows.positive)

theorem Edge.flat_return (h : Edge P K J .left z c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ha : scale 1 K ≤ oddBranch P (firstOddAtLeast K) z) :
    mean c (c.k-1) z + mean c (c.k+1) z ≤ 2 * mean c c.k z := by
  have hz := zero_lt_one.trans (h.arithmetic hp hk).2
  have he := h.left_flat hz ha
  rw [fall_eq hz h.rows,tilt] at he
  apply le_of_not_gt
  intro hx
  exact he.not_gt (mul_pos h.rows.positive (sub_pos.mpr hx))

theorem Edge.means (hi : Edge P K J .left u i) (hm : Edge P K J .right v m)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hle : u ≤ v) :
    ((i.k:ℝ)+1 - reference P K u) * bend i u ≤
      ((m.k:ℝ)+1 - reference P K v) * bend m v := by
  rw [← hi.fall_at hp hk,← hm.fall_at hp hk]
  exact hi.ordered hm hp hk hle

end Patterns.Weighted.AxisBand
