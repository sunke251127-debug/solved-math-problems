import Patterns.AxisFlowBroadLinear

/-!
# The correction from the second root

A bound on the linear coefficient determines the
secondary displacement once the leading root has
been localized.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadWindow.other (h : BroadWindow c z x b m) (ht : 0 ≤ t) (hl : (m:ℝ)*t ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    let q := waveRatio (Density.share c.p x z)
    let d := (m:ℝ)*t
    ‖B+(q:ℂ)‖ ≤ d ∧ |(B+(q:ℂ)).re| ≤ 3*d^2 := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp)
    h.data.center.1.1 h.data.center.1.2 h.data.weight
  obtain ⟨ha,hb⟩ := broad_linear hq he hf (h.ordinary ht)
  have hc := (h.distance ht hl hq).2
  have hd := (Complex.abs_re_le_norm _).trans hc
  have hv : 0 ≤ (m:ℝ)*t := by positivity
  dsimp only
  rw [show B+(waveRatio (Density.share c.p x z):ℂ) =
      (A+B-↑(1-waveRatio (Density.share c.p x z):ℝ))-(A-1) by push_cast; ring]
  constructor
  · apply (norm_sub_le _ _).trans
    linarith only [ha,hc,hv,mul_le_mul_of_nonneg_right hl hv]
  rw [Complex.sub_re]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith only [hb,hd,sq_nonneg ((m:ℝ)*t)]

theorem broad_root_identity (A B : ℂ) (q v : ℝ) :
    (↑(1+q:ℝ):ℂ)*(A-1+↑(v/2:ℝ)) =
      A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)+(A-1)*(B+(q:ℂ)) := by
  push_cast
  ring

theorem broad_root_norm (hd : 0 ≤ d) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (ha : ‖A-1‖ ≤ 2*v/3) (hb : ‖B+(q:ℂ)‖ ≤ d)
    (hh : ‖A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)‖ ≤ 2*d*((1+q)*v)) :
    ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v := by
  have hn := norm_add_le (A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)) ((A-1)*(B+(q:ℂ)))
  have hg : 0 < 1+q := by positivity
  rw [← broad_root_identity,norm_mul,Complex.norm_of_nonneg hg.le,norm_mul] at hn
  apply le_of_mul_le_mul_left _ hg
  linarith only [hn,hh,mul_le_mul ha hb (norm_nonneg _) (by positivity),
    show 0 ≤ d*v*q by positivity]

end Patterns.Weighted.AxisFlow
