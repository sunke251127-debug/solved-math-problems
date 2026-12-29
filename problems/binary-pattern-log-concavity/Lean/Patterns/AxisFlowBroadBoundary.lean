import Patterns.AxisFlowBroadMix

/-!
# The normalized boundary factor

The boundary normalization controls both size and
real displacement on the inner arc, independently
of the value of the positive root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadWindow.turn_bound (h : BroadWindow c z x b m) (ht : 0 ≤ t) :
    |AxisPressure.speed c.p z x*t| ≤ 2*((m:ℝ)*t) := by
  have hs := zero_le_one.trans h.data.speed_lower
  rw [abs_of_nonneg (mul_nonneg hs ht)]
  linarith only [mul_le_mul_of_nonneg_right h.speed_upper ht]

theorem BroadWindow.mix (h : BroadWindow c z x b m) (ht : 0 ≤ t)
    (hl : (m:ℝ)*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    let d := (m:ℝ)*t
    ‖tinyMix c z x t A‖ ≤ 1 ∧ BroadNear (tinyMix c z x t A) (5*d) (14*d^2) := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  have hz := h.data.weight
  have hw := wave_decay hh (arc_norm hx.le t)
  have ha := (hq.cut hp hx hh hz).1.trans hw.2
  have hu : ‖phaseFree x t‖ ≤ 1 := by rw [phase_free_norm hx hh]; exact hw.2
  have hy : |-AxisPressure.speed c.p z x*t| ≤ 2*((m:ℝ)*t) := by rw [neg_mul,abs_neg]; exact h.turn_bound ht
  have hd := broad_ends (by positivity) hl (frame_extra c).1 (broad_free_near hx hh h.free ht)
    hu (h.distance ht hl hq).2 ha hy
  constructor
  · rw [tinyMix,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
      (circle_boundary c hx hh hz t ha)
  have hn := wave_root_pos hp hx hh hz
  rw [tiny_mix_eq]
  exact broad_convex (by positivity) hd.1 hd.2

end Patterns.Weighted.AxisFlow
