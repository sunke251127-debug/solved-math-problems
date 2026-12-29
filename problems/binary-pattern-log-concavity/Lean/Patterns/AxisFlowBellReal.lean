import Patterns.AxisFlowBellComparison

/-!
# Projection to the real readings

The error for the second root is added in
absolute value. The projection onto the real
axis does not increase either error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_projection (hq : 0 ≤ q) (hl : q ≤ 1) (ha : ‖A-X‖ ≤ x) (hb : ‖B-Y‖ ≤ x)
    (he : ‖2*X-(q:ℂ)*Y-(v:ℂ)‖ ≤ y) :
    |2*A.re-q*B.re-v| ≤ y+3*x := by
  have hx := (norm_nonneg _).trans ha
  have ht := Complex.abs_re_le_norm (2*A-(q:ℂ)*B-(v:ℂ))
  rw [Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul,
    two_mul,Complex.add_re,← two_mul] at ht
  apply ht.trans
  rw [← two_mul A,show 2*A-(q:ℂ)*B-(v:ℂ) =
    (2*X-(q:ℂ)*Y-(v:ℂ))+(2*(A-X)-(q:ℂ)*(B-Y)) by ring]
  apply (norm_add_le _ _).trans
  apply add_le_add he
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_of_nonneg hq]
  linarith only [ha,hb,mul_le_of_le_one_left (norm_nonneg (B-Y)) hl]

variable {h : SaddlePoint c z x}

theorem BellWindow.real (b : BellWindow h t A B) (hq : 0 ≤ q) (hl : q ≤ 1)
    (he : 1/4 ≤ Density.share c.p x z) (d : ArcSide) :
    let u := waveSD c z x*t
    let H := focusDrift c z x^2
    let e := Density.share c.p x z
    |h.focus d q u-bellTarget q H e u| ≤ bellError u ((c.p:ℝ)*t) H+3/10^16 := by
  dsimp only [SaddlePoint.focus,SaddlePoint.track]
  rw [mul_div_cancel_left₀ _ h.sd_pos.ne']
  have hh := bell_projection hq hl
    (h.frame_error b.range he b.absolute b.pair d .curv .count)
    (h.frame_error b.range he b.absolute b.pair d .mid .count) (b.comparison hq hl d)
  exact hh.trans_eq (by ring)

end Patterns.Weighted.AxisFlow
