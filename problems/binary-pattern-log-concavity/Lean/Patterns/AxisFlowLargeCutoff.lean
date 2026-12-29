import Patterns.AxisFlowCentralTolerance

/-!
# The two-interval theorem for large cutoffs and long patterns

All nine readings meet their tolerances with the
same positive normalization. This contradicts the
necessary condition for a counterexample. There is
no numerical certificate or integral premise.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem SaddlePoint.model_estimate (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) {o : ArcSide} (hs : slopeSide o c z) :
    h.modelError o (π/thinMass (Density.share c.p x z)) (slopeTolerance o) := by
  obtain ⟨hg,ht⟩ := h.relative_step hr hk hs
  intro m i
  have ha := h.central_normalized hr hk o m i
  rw [SaddlePoint.centralTrack] at ha
  exact central_tolerance (thin_mass_floor h.height_range.1) hg ht
    (central_total_cost ha (h.central_integrated hr hk i m o))

theorem large_cutoff {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K) := by
  by_contra hn
  obtain ⟨c,hc,z,x,h,hr,o,hs,he⟩ := slope_obstruction hp hk hn
  obtain ⟨m,i,hi⟩ := he (π/thinMass (Density.share c.p x z))
  exact (not_lt_of_ge (h.model_estimate hr (hk.trans hc.2) hs m i)) hi

end Patterns.Weighted.AxisFlow
