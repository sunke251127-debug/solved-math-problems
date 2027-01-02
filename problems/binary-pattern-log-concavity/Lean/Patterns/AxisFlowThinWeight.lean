import Patterns.AxisFlowThinRadius

/-!
# Lower weight at very small shares

The discriminant identity converts the reflected
sum into a bound in the natural weight coordinate.
The upper bound from the witness then prevents
the product of share and slot count from vanishing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_identity (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    4*z*x^p*Density.share p x z^2=(1-Density.share p x z^2)*Density.words p x^2 := by
  have hd := saddle_identity p hx hz
  have hh : Density.share p x z^2*Density.gap p z x^2=Density.words p x^2 := by
    rw [← mul_pow,show Density.share p x z=Density.words p x/Density.gap p z x from rfl,
      div_mul_cancel₀ _ (Density.gap_pos hx hz).ne']
  linarith only [hh,congrArg (fun y => y*Density.share p x z^2) hd]

theorem SaddlePoint.thin_weight (h : SaddlePoint c z x) (hr : h.range)
    (he : Density.share c.p x z ≤ 1/100) :
    55/100 ≤ z/(c.p:ℝ)^2*Density.share c.p x z^2 := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hs := (Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight).1
  have ht : 99/100 ≤ 1-Density.share c.p x z^2 := by
    linarith only [pow_le_pow_left₀ hs.le he 2]
  have hw := mul_le_mul ht (h.thin_words hr he) (by positivity) (by linarith only [ht])
  rw [← thin_identity c.p hx h.weight] at hw
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hx c.p)
  linarith only [hw,mul_pos (sq_pos_of_pos hp) (pow_pos hx c.p)]

theorem thin_size (hk : 1000 ≤ y) (hs : y ≤ t) (he : 0 < e)
    (hl : 55/100 ≤ w*e^2) (hu : w ≤ 85*(y+2)^2) :
    8/100 ≤ t*e := by
  have ht : 0 < t := by linarith only [hk,hs]
  have hh := pow_le_pow_left₀ (show 0 ≤ y+2 by linarith only [hk])
    (show y+2 ≤ 1002/1000*t by linarith only [hk,hs]) 2
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hl,mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) (sq_nonneg e)]

end Patterns.Weighted.AxisFlow
