import Patterns.AxisFlowBroadOther

/-!
# From the averaged equation to the leading root

In the real part, the mixed correction involves
either the cubic error of the leading root or the
real displacement of the other root. Both have the
extra factor needed for the integrated estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_root_real (hd : 0 ≤ d) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v)
    (hb : ‖B+(q:ℂ)‖ ≤ d) (hc : |(B+(q:ℂ)).re| ≤ 3*d^2)
    (hh : |(A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)).re| ≤ 4*d^2*((1+q)*v)) :
    |(A-1+↑(v/2:ℝ)).re| ≤ 9*d^2*v := by
  have hg : 0 < 1+q := by positivity
  apply le_of_mul_le_mul_left _ hg
  conv_lhs => lhs; rw [← abs_of_pos hg]
  rw [← abs_mul,← Complex.re_ofReal_mul,broad_root_identity,Complex.add_re]
  apply (abs_add_le _ _).trans
  have hm : |((A-1)*(B+(q:ℂ))).re| ≤ 8/3*d*v*d+v/2*(3*d^2) := by
    rw [show (A-1)*(B+(q:ℂ)) =
        (A-1+↑(v/2:ℝ))*(B+(q:ℂ))-(↑(v/2:ℝ):ℂ)*(B+(q:ℂ)) by ring,
      Complex.sub_re,Complex.re_ofReal_mul]
    apply (abs_sub_le _ 0 _).trans
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v/2)]
    apply (add_le_add (Complex.abs_re_le_norm _) le_rfl).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul ha hb (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith only [hh,hm,show 0 ≤ d^2*v*q by positivity,show 0 ≤ d^2*v by positivity]

theorem BroadWindow.root (h : BroadWindow c z x b m) (ht : 0 ≤ t) (hl : (m:ℝ)*t ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    let d := (m:ℝ)*t
    let v := t^2*Density.spread c.p x (Density.share c.p x z)
    ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v ∧ |(A-1+↑(v/2:ℝ)).re| ≤ 9*d^2*v := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  have hr := (wave_ratio_range he hf).1.le
  have hv := mul_nonneg (sq_nonneg t) (Density.spread_pos hp hx hh he hf).le
  have hd : 0 ≤ (m:ℝ)*t := by positivity
  have ha := (h.distance ht hl hq).1
  obtain ⟨hb,hc⟩ := h.other ht hl hq
  have hm := h.average ht (hl.trans (by norm_num))
  dsimp only at hm
  rw [hq.lin,hq.const] at hm
  have hn := broad_root_norm hd hv hr ha hb hm.1
  exact ⟨hn,broad_root_real hd hv hr hn hb hc hm.2⟩

end Patterns.Weighted.AxisFlow
