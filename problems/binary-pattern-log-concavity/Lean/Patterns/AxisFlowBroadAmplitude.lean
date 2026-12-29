import Patterns.AxisFlowBroadGap

/-!
# The error of the full amplitude

Multiplying the reciprocal gap and the normalized
boundary average gives a real displacement of order
two even though the norm error has order one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadWindow.amplitude (h : BroadWindow c z x b m) (ht : 0 ≤ t)
    (hl : (m:ℝ)*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    let d := (m:ℝ)*t
    BroadNear (tinyAmp c z x t A B) (7*d) (31*d^2) := by
  have hg := (pulse_gain (show 0 < c.p from c.hp) h.data.center.1.1
    h.data.center.1.2 h.data.weight).1.le
  have hd := mul_nonneg (Nat.cast_nonneg m) ht
  obtain ⟨ha,hb⟩ := h.other ht hl hq
  obtain ⟨hc,he⟩ := broad_gap hd hl (h.distance ht hl hq).2 ha hb
  have hr := broad_inverse hg hd hl hc he
  obtain ⟨hn,hm⟩ := h.mix ht hl hq
  exact (hr.mul hm hn).weaken (le_of_eq (by ring)) (le_of_eq (by ring))

theorem broad_envelope (hd : 0 ≤ d) (hw : 0 ≤ w) (ha : ‖X‖ ≤ w)
    (hb : ‖X-(g:ℂ)‖ ≤ (1+3*u^2)*d*w)
    (hc : |(X-(g:ℂ)).re| ≤ (2+10*u^2+5*u^4)*d^2*w)
    (hy : BroadNear Y (7*d) (31*d^2)) (hg : 0 ≤ g) (hl : g ≤ w) :
    ‖X*Y-(g:ℂ)‖ ≤ (8+3*u^2)*d*w ∧
      |(X*Y-(g:ℂ)).re| ≤ (40+31*u^2+5*u^4)*d^2*w := by
  constructor
  · rw [show X*Y-(g:ℂ) = X*(Y-1)+(X-(g:ℂ)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith only [hb,mul_le_mul ha hy.1 (norm_nonneg _) hw]
  rw [show X*Y-(g:ℂ)=(X-(g:ℂ))+(g:ℂ)*(Y-1)+(X-(g:ℂ))*(Y-1) by ring,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (Complex.abs_re_le_norm _)).trans
  rw [abs_mul,abs_of_nonneg hg,norm_mul]
  linarith only [hc,mul_le_mul hl hy.2 (abs_nonneg _) hw,mul_le_mul hb hy.1 (norm_nonneg _)
    (by positivity)]

end Patterns.Weighted.AxisFlow
