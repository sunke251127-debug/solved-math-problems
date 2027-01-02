import Patterns.AxisFlowTinyEnds

/-!
# A convex combination at the boundary

The boundary divided by the root can be large. The
normalizing factor turns it into a weight in [0,1].
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def tinyMix (c : Center) (z x t : ℝ) (A : ℂ) :=
  (A+pulseBoundary c z x t)/(frameEdge c z x:ℂ)*phaseFree x t^frameExtra c

theorem tiny_mix_eq (c : Center) (z x t : ℝ) (A : ℂ) :
    let a := (boundary c:ℝ)/Density.root c.p z x
    let n := frameExtra c
    tinyMix c z x t A = (phaseFree x t^n*A+
      (a:ℂ)*(phaseFree x t^(n+1)*frameClock c.p x z t))/↑(1+a:ℝ) := by
  dsimp only [tinyMix,pulseBoundary,phaseScale,phaseStep,frameClock,speed,frameEdge]
  push_cast
  rw [pow_succ]
  simp only [div_eq_mul_inv]
  ring

theorem tiny_convex (ha : 0 ≤ a) (hx : ‖X-1‖ ≤ v) (hy : ‖Y-1‖ ≤ v) :
    ‖(X+(a:ℂ)*Y)/↑(1+a:ℝ)-1‖ ≤ v := by
  have hh : 0 < 1+a := by positivity
  have hn : (↑(1+a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [div_sub_one hn,show X+(a:ℂ)*Y-↑(1+a:ℝ) = (X-1)+(a:ℂ)*(Y-1) by push_cast; ring,
    norm_div,Complex.norm_of_nonneg hh.le,div_le_iff₀ hh]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg ha]
  linarith only [hx,mul_le_mul_of_nonneg_left hy ha]

theorem CompactScan.tiny_mix (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : 0 ≤ t) (ha : ‖A-1‖ ≤ 1/1000000) :
    ‖tinyMix c z x t A-1‖ ≤ 2001/1000*t+1/1000000 := by
  obtain ⟨hx,hh⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  have hn := (frame_extra c).1
  have hl := wave_root_pos hp hx hh h.data.weight
  have hs := tiny_speed hp h.small hx hu h.data.weight h.upper.le
  rw [tiny_mix_eq]
  exact tiny_convex (by positivity) (tiny_ordinary hx hu ht hn ha)
    (tiny_special hx hu ht (Nat.succ_pos (frameExtra c)) (by omega) h.data.speed_lower hs)

end Patterns.Weighted.AxisFlow
