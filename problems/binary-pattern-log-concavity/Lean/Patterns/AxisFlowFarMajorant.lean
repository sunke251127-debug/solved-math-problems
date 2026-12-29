import Patterns.AxisFlowFarPositive

/-!
# An integrable majorant for the signed tail

On the inner arc the Gaussian bound for the
second branch fits inside one extra copy of
the majorant for the first branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.abs_read (h : FarShort P K c z x b) (hu : 0 ≤ u)
    (hh : u ≤ pulseEnd c z x) :
    |pulseRead c z x (farLevel P K z+1/10^12) u| ≤
      6*(Density.profile c.p x z+1)*broadTail u+5*farOutside c x := by
  have hp := h.band.height
  have ht : 0 ≤ bellWeight u := (Real.exp_pos _).le
  have hb : 0 ≤ broadTail u := by unfold broadTail; positivity
  rcases le_total (1/20) (164*(u/waveSD c z x)) with hl|hl
  · exact (h.signed_outside hu hh hl).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨A,B,hq,hd,he⟩ := h.split hu hh hl
  have hm := h.main_read hu hl hq hd
  have hs := (Complex.abs_re_le_norm _).trans (h.second_inner hu hl hq)
  have hc : 4*bellWeight u ≤ broadTail u := by
    unfold broadTail
    linarith only [mul_nonneg (sq_nonneg u) ht]
  rw [he]
  apply (abs_add_le _ _).trans
  linarith only [hm,hs,hc,mul_nonneg hp hb,far_outside_pos c x]

end Patterns.Weighted.AxisFlow
