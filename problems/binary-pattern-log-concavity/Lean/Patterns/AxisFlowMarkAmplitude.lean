import Patterns.AxisFlowMarkCancel

/-!
# The complete amplitude in the rate mode

The remaining edge term and the derivative of
the divided difference are bounded without using
any powers of the number of slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_amplitude {b : ℕ} {L' : ℂ} (ha : ‖A‖ ≤ R) (hr : 0 ≤ R)
    (hh : ‖H‖ ≤ w) (hj : ‖J‖ ≤ 16) (he : ‖G‖ ≤ 3) (hl : ‖L'‖ ≤ 2) :
    ‖H*(A+b)+G*(A-R)+J*(A-L'*(A+b))‖ ≤ (w+54)*(R+b) := by
  have hb : ‖A+(b:ℂ)‖ ≤ R+b := by
    simpa only [Complex.norm_natCast] using (norm_add_le A (b:ℂ)).trans (add_le_add ha le_rfl)
  have hd : ‖A-(R:ℂ)‖ ≤ 2*R := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_of_nonneg hr]
    linarith only [ha]
  have hw := (norm_nonneg _).trans hh
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,norm_mul]
  linarith only [mul_le_mul hh hb (norm_nonneg _) hw,
    mul_le_mul he hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3),
    mul_le_mul hj (second_bracket ha hl b) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 16),
    Nat.cast_nonneg (α:=ℝ) b]

theorem SaddlePoint.amplitude_bound (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V) (d : ArcSide) :
    ‖waveAmp d c z x (arcPoint x t) (U-V) U‖ ≤
      (18*(waveSD c z x*t)^2+74)*(Density.root c.p z x+boundary c) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hn := arc_norm hx.le t
  have hd := hh.separated (show 0 < c.p from c.hp) hx hu h.weight ht
  have hp := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  have hv := (half_pos hp).trans_le hd
  rw [waveAmp,show 18*(waveSD c z x*t)^2+74=18*(waveSD c z x*t)^2+20+54 by ring]
  refine mark_amplitude (hh.bound (show 0 < c.p from c.hp) hx hu h.weight) hp.le (h.offset_bound hr ht hh d) ?_
    (h.edge_bound hr) ?_
  · rw [norm_div,div_le_iff₀ hv]
    linarith only [hd,h.j_bound hr hn]
  rw [norm_div,div_le_iff₀ hv]
  linarith only [hd,wave_steps_norm c.p hu hn,wave_words_le (show 0 < c.p from c.hp) hx hu h.weight]

end Patterns.Weighted.AxisFlow
