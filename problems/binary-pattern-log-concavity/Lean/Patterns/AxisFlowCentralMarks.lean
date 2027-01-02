import Patterns.AxisFlowCentralNoise

/-!
# Linear bounds for the two marked terms

The estimate for the tilt absorbs one power of the
step length. The sum of the two variances is not needed
for these lower-order terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

theorem BellWindow.small_marks (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k)
    (hh : PhysicalPair c.p x z t U V) :
    ‖↑(waveExtra c)*((saddleTilt c.p x:ℂ)*waveDelta x (arcPoint x t))‖ ≤ 4*((c.p:ℝ)*t) ∧
    ‖waveJ c.p x (arcPoint x t)/(U-V)‖ ≤ 3*((c.p:ℝ)*t) := by
  have hp : 0 < c.p := c.hp
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨_,hm,hv,_⟩ := h.mark_variances b.range
  have ht := b.pos
  have hw := b.band
  have hd := mul_le_mul_of_nonneg_right (h.cubic_tilt b.range hk) hw
  have hf := (h.free_control b.range t).size
  have ho := (hh.mark hp hx hu h.weight h.loss b.sector).size
  rw [abs_of_nonneg ht] at hf ho
  have he : 0 ≤ |saddleTilt c.p x| * t := by positivity
  constructor
  · rw [norm_mul,Complex.norm_of_nonneg (wave_extra c).1]
    linarith only [mul_le_mul_of_nonneg_right (wave_extra c).2
      (norm_nonneg ((saddleTilt c.p x:ℂ)*waveDelta x (arcPoint x t))),
      hf,hd,hw,mul_le_mul_of_nonneg_left hv he]
  linarith only [ho,hd,hw,mul_le_mul_of_nonneg_left (hm.trans hv) he]

theorem BellWindow.noise (b : BellWindow h t A B) (hk : 1000000000000000000 ≤ c.k)
    (hh : PhysicalPair c.p x z t U V) :
    ‖centralNoise c z x t U V‖ ≤
      16*((c.p:ℝ)*t)*(Density.root c.p z x+boundary c) := by
  have hp : 0 < c.p := c.hp
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨hf,ho⟩ := b.small_marks hk hh
  have hr := wave_root_pos hp hx hu h.weight
  have hn := (hh.near hp hx hu h.weight b.sector).1
  rw [abs_of_nonneg b.pos] at hn
  rw [centralNoise]
  refine central_noise_cost b.band hr.le (hh.bound hp hx hu h.weight) hn hf ho
    (h.edge_bound b.range) ?_ _
  have hd := hh.separated hp hx hu h.weight b.sector
  rw [norm_div,div_le_iff₀ ((half_pos hr).trans_le hd)]
  linarith only [hd,wave_steps_norm c.p hu (arc_norm hx.le t),wave_words_le hp hx hu h.weight]

end Patterns.Weighted.AxisFlow
