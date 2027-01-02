import Patterns.AxisFlowBroadCompose

/-!
# The real error of the leading branch

On the standardized central interval all the
dependence on the slot count is now in the
square of the ratio m / σ.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_estimate (hh : 0 ≤ H) (hb : 0 ≤ b) (hl : b ≤ 1) (hd : d=q*u)
    (ha : ‖X-(bellModel u:ℂ)‖ ≤ (8+3*u^2)*d*bellWeight u)
    (hc : |(X-(bellModel u:ℂ)).re| ≤ (40+31*u^2+5*u^4)*d^2*bellWeight u)
    (he : ‖Y-↑(H*u^2-(b+1/10^12):ℝ)‖ ≤ (H+1)*(1+3*u^2)*d)
    (hf : |(Y-↑(H*u^2-(b+1/10^12):ℝ)).re| ≤ (H+1)*(3+14*u^2)*d^2) :
    |(X*Y).re-broadModel H b u| ≤ (H+1)*q^2*broadError u := by
  have hg : |bellModel u| ≤ bellWeight u := by
    rw [abs_of_pos (bell_weight u).1]
    exact (bell_weight u).2
  apply (broad_compose ha hc he hf hg (broad_model_bound hh hb hl u)).trans_eq
  rw [hd,broadError,broadPolynomial]
  ring

theorem BroadWindow.estimate (h : BroadWindow c z x b m) (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let H := Density.profile c.p x z
    |(pulseBranch c z x (b+1/10^12) (u/waveSD c z x) A B).re-broadModel H b u| ≤
      (H+1)*broadRatio c z x m^2*broadError u := by
  have hm := h.central_angle hu hl
  obtain ⟨ha,hc⟩ := h.envelope hu hm hq
  obtain ⟨he,hf⟩ := h.kernel hu hm hq
  dsimp only
  rw [broad_factor]
  exact broad_estimate h.height h.data.floor h.data.ceiling
    (by unfold broadRatio; ring) ha hc he hf

theorem CompactBand.central_read (h : CompactBand c z x m) (hu : 0 ≤ u) (hl : u ≤ 10) :
    let H := Density.profile c.p x z
    broadModel H 1 u-(H+1)*broadRatio c z x m^2*broadError u-broadWaste c ≤
      pulseRead c z x (1+1/10^12) u := by
  have hh : u ≤ pulseEnd c z x := by linarith only [hl,h.scan.data.full]
  obtain ⟨A,B,hq,_,hd⟩ := h.inner_split hu hh (h.window.central_angle hu hl)
  have he := h.window.estimate hu hl hq
  dsimp only at he ⊢
  linarith only [(abs_le.mp hd).1,(abs_le.mp he).1]

end Patterns.Weighted.AxisFlow
