import Patterns.AxisFlowCentralEndpoint

/-!
# Fitting the two tolerances

The central integral is multiplied by pi before
adding the bound for the omitted part of the circle.
The exact truncated mass supplies a common denominator
bounded away from zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem central_outer_cost (ha : |a-b*(d/π)| ≤ 1/5000000) :
    |π*a-b*d| ≤ 4/5000000 := by
  have hp := Real.pi_pos
  rw [show π*a-b*d=π*(a-b*(d/π)) by field_simp <;> ring,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul Real.pi_lt_four.le ha (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem central_total_cost (ha : |a-b*(d/π)| ≤ 1/5000000)
    (hb : |b*d-e*y| ≤ g*5805+1/10^9) :
    |π*a-e*y| ≤ g*5805+1/10^6 := by
  apply (abs_sub_le _ (b*d) _).trans
  linarith only [central_outer_cost ha,hb]

theorem central_tolerance (he : 5/12 ≤ e) (hg : g ≤ s/40000) (hs : 1/2500 ≤ s)
    (ha : |π*a-e*y| ≤ g*5805+1/10^6) : |π/e*a-y| ≤ s := by
  have hp : 0 < e := by linarith only [he]
  rw [show π/e*a-y = (π*a-e*y)/e by field_simp <;> ring,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [ha,hg,hs,mul_le_mul_of_nonneg_left he (show 0 ≤ s by linarith only [hs])]

theorem SaddlePoint.relative_step (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) {o : ArcSide} (hs : slopeSide o c z) :
    (c.p:ℝ)/waveSD c z x ≤ slopeTolerance o/40000 ∧ 1/2500 ≤ slopeTolerance o := by
  cases o with
  | before =>
    rw [slopeTolerance]
    exact ⟨((h.frequency hr hk).2 (hs rfl)).trans_eq (by norm_num),le_rfl⟩
  | after =>
    rw [slopeTolerance]
    exact ⟨(h.frequency hr hk).1.trans_eq (by norm_num),by norm_num⟩

end Patterns.Weighted.AxisFlow
