import Patterns.AxisFlowBroadSingle

/-!
# The full power at a standardized frequency

The identity r v = u² removes the large slot count
from both error terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_total (hr : 100 ≤ r) (hv : 0 ≤ v) (hh : v ≤ 1/100) (he : (r:ℝ)*v = u^2)
    (hd : 0 ≤ d) (hl : d ≤ 1/20) (hs : v ≤ 9/4*d^2)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v) (hb : |(A-1+↑(v/2:ℝ)).re| ≤ 9*d^2*v) :
    ‖A^r-(bellModel u:ℂ)‖ ≤ 3*u^2*d*bellWeight u ∧
      |(A^r-(bellModel u:ℂ)).re| ≤ (10*u^2+5*u^4)*d^2*bellWeight u := by
  obtain ⟨hm,hn⟩ := broad_damp hv hh hl ha
  obtain ⟨hc,hk⟩ := broad_single hv hd hl hs ha hb
  have hx : 0 ≤ broadBase v := (Real.exp_pos _).le
  have ht := broad_powers (r:=r) (by omega) hx hm hn hc hk
    (broad_power_decay hr (by omega) hv he) (broad_power_decay hr (by omega) hv he)
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul,
    show (r:ℝ)* -(v/2) = -(u^2/2) by linarith only [he]] at ht
  have hw : 0 ≤ bellWeight u := (Real.exp_pos _).le
  change ‖A^r-(bellModel u:ℂ)‖ ≤ _ ∧ |(A^r-(bellModel u:ℂ)).re| ≤ _ at ht
  rw [show (r:ℝ)*(3*d*v) = 3*u^2*d by rw [← he]; ring,
    show (r:ℝ)*(10*d^2*v)+(r:ℝ)^2*(3*d*v)^2/2 =
      (10*u^2+9/2*u^4)*d^2 by
        rw [show u^4=(u^2)^2 by ring,← he]
        ring] at ht
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ u^4 by positivity]) (sq_nonneg d)) hw)⟩

end Patterns.Weighted.AxisFlow
