import Patterns.AxisFlowSlopeStability

/-!
# A necessary violation among nine coordinates

The first contact has the sharper tolerance and the
smaller frequency. The second contact uses the larger
tolerance. Both statements hold for every common scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def slopeTolerance : ArcSide → ℝ
  | .before => 1/2500
  | .after => 1/100

def slopeSide (o : ArcSide) (c : Center) (z : ℝ) : Prop :=
  o = .before → z/(c.p:ℝ)^2 < 506

theorem SaddlePoint.failed_model (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hd : h.discrepancy) :
    ∃ o : ArcSide, slopeSide o c z ∧ ∀ u, ¬h.modelError o u (slopeTolerance o) := by
  rcases hd with ⟨hz,_,_,hf⟩|⟨_,_,_,hf⟩
  · refine ⟨.before,fun _ => hz,?_⟩
    intro u hm
    have ht := h.model_slope hr hk .before (u:=u) (E:=1/2500) (by norm_num) (by norm_num) hm
    linarith only [hf,(abs_le.mp ht).1]
  refine ⟨.after,⟨?_,?_⟩⟩
  · simp [slopeSide]
  intro u hm
  have ht := h.model_slope hr hk .after (u:=u) (E:=1/100) (by norm_num) (by norm_num) hm
  linarith only [hf,(abs_le.mp ht).2]

theorem slope_obstruction {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧
      ∃ o : ArcSide, slopeSide o c z ∧ ∀ u : ℝ, ∃ m : WaveMode, ∃ w : WavePart,
        slopeTolerance o < |u*w.read (h.normalized o m)-w.read (slopeModel o c z x m)| := by
  obtain ⟨c,hc,z,x,h,hr,hd⟩ := precise_wide hp hk hn
  obtain ⟨o,ho,he⟩ := h.failed_model hr (hk.trans hc.2) hd
  refine ⟨c,hc,z,x,h,hr,o,ho,?_⟩
  intro u
  by_contra! ht
  exact he u ht

end Patterns.Weighted.AxisFlow
