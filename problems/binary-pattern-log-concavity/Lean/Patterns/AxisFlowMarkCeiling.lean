import Patterns.AxisFlowMarkDifferences

/-!
# All nine amplitudes after dividing out the mass

The real edge factor removes the physical root
and boundary scale. The resulting estimate has
no positive power of the score at a fixed
standardized coordinate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def markCeiling (c : Center) (z x t : ℝ) :=
  2*(1+2*markWidth c t)^2*markSize c z x t

theorem mark_size_pos (c : Center) (z x t : ℝ) : 0 < markSize c z x t :=
  lt_of_lt_of_le (by positivity) (mark_size c z x t).1

theorem SaddlePoint.edge_control (h : SaddlePoint c z x)
    (hd : Density.root c.p z x/2 ≤ ‖D‖) :
    Density.root c.p z x+boundary c ≤ 2*‖D*(frameEdge c z x:ℂ)‖ := by
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hh := zero_lt_one.trans_le h.frame_edge
  have he : Density.root c.p z x*frameEdge c z x = Density.root c.p z x+boundary c := by
    rw [frameEdge,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  rw [norm_mul,Complex.norm_of_nonneg hh.le]
  linarith only [he,mul_le_mul_of_nonneg_right hd hh.le]

theorem SaddlePoint.mark_ceiling (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    ‖frameAmp w m d c z x t A B‖ ≤ markCeiling c z x t := by
  obtain ⟨hy,hg⟩ := h.mark_adjacent hr ht hh
  obtain ⟨hm,hj⟩ := h.mode_size hr ht hh d m
  have hs := h.edge_control (hh.separated (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight ht)
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hn := (show 0 < Density.root c.p z x+boundary c by positivity).trans_le hs
  have hk := mark_size_pos c z x t
  simp only [frameAmp]
  rw [norm_div,div_le_iff₀ (by linarith only [hn])]
  apply (mark_form w (saddle_scale_pos c).le hy hg hm hj).trans
  unfold markCeiling
  linarith only [mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (1+2*markWidth c t)^2*markSize c z x t)]

end Patterns.Weighted.AxisFlow
