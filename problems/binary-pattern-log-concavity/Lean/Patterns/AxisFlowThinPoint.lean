import Patterns.AxisFlowThinReading

/-!
# Pointwise control of the unmodified count integrands

Selection of the two roots is made at a single
angle. The functions integrated below are the
original continuous readings.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_point (h : SaddlePoint c z x) (hr : h.range)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) (hu : 0 ≤ u) (hw : u ≤ 10) (d : ArcSide) :
    let e := Density.share c.p x z
    let g := Density.profile c.p x z
    let y := thinPower (slotsAt c) e
    |h.track d .mid .count u-bellTarget (-1) 0 e u| ≤ thinError 0 y e u ∧
    |2*h.track d .curv .count u-bellTarget 0 g e u| ≤ thinError g (4*slotsAt c*y) e u := by
  have hd := h.sd_pos
  have ht : 0 ≤ u/waveSD c z x := div_nonneg hu hd.le
  have ha : (c.p:ℝ)*(u/waveSD c z x) ≤ u/400000 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hn hu]
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  have hb : BellWindow h (u/waveSD c z x) A B :=
    ⟨hr,ht,by linarith only [ha,hw],by rwa [mul_div_cancel₀ _ hd.ne'],hh⟩
  have hf := hb.thin_reading hn d
  dsimp only at hf
  rw [mul_div_cancel₀ _ hd.ne'] at hf
  exact hf

end Patterns.Weighted.AxisFlow
