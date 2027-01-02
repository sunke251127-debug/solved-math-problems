import Patterns.AxisFlowTinyMix

/-!
# The amplitude before applying the final clock

Near zero the ratio of root separations is close to
one. The boundary estimate then transfers directly to
the whole amplitude without the last rotation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def tinyAmp (c : Center) (z x t : ℝ) (A B : ℂ) :=
  (pulseGain c.p x z:ℂ)/(A-B)*tinyMix c z x t A

theorem tiny_ratio (hq : 0 ≤ q) (ha : ‖A-1‖ ≤ 1/1000000)
    (hb : ‖B+(q:ℂ)‖ ≤ 1/1000000) (hd : (1+q)/2 ≤ ‖A-B‖) :
    ‖(↑(1+q:ℝ):ℂ)/(A-B)-1‖ ≤ 1/100000 := by
  have hn : 0 < ‖A-B‖ := by linarith only [hd,hq]
  rw [div_sub_one (norm_pos_iff.mp hn),norm_div,div_le_iff₀ hn,
    show (↑(1+q:ℝ):ℂ)-(A-B) = (B+(q:ℂ))-(A-1) by push_cast; ring]
  apply (norm_sub_le _ _).trans
  linarith only [ha,hb,hd,hq]

theorem tiny_amp_product (ht : 0 ≤ t) (ha : ‖X-1‖ ≤ 1/100000)
    (hb : ‖Y-1‖ ≤ 2001/1000*t+1/1000000) (hn : ‖Y‖ ≤ 1) :
    ‖X*Y‖ ≤ 101/100 ∧ ‖X*Y-1‖ ≤ 201/100*t+1/10000 := by
  have hh := norm_sub_norm_le X 1
  rw [norm_one] at hh
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans (by linarith only [ha,hh])
  rw [show X*Y-1 = (X-1)*Y+(Y-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith only [ha,hb,ht,mul_le_of_le_one_right (norm_nonneg (X-1)) hn]

theorem tiny_amp_eq (c : Center) (z x t : ℝ) (A B : ℂ) :
    pulseAmp c z x t A B = tinyAmp c z x t A B*frameClock c.p x z t := by
  unfold pulseAmp tinyAmp tinyMix
  ring

end Patterns.Weighted.AxisFlow
