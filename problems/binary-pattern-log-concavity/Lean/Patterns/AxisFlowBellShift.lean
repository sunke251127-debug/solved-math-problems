import Patterns.AxisFlowBellLead

/-!
# The scale of a single neighboring shift

The standardized angle is at most twice the
product of the slot scale and the angular width.
This controls the centered displacement even
when the geometric variance is very small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellNeighbor (c : Center) (z x t : ℝ) (A : ℂ) :=
  A*phaseUnit (AxisPressure.speed c.p z x*t)

def bellDiff (l : ℝ) (Y : ℂ) := (l:ℂ)*(Y-1)

variable {h : SaddlePoint c z x}

theorem BellWindow.coord (b : BellWindow h t A B) : 0 ≤ waveSD c z x*t :=
  mul_nonneg h.sd_pos.le b.pos

theorem BellWindow.band (b : BellWindow h t A B) : 0 ≤ (c.p:ℝ)*t :=
  mul_nonneg (Nat.cast_nonneg _) b.pos

theorem BellWindow.width (b : BellWindow h t A B) :
    waveSD c z x*t ≤ 2*((c.p:ℝ)*t)*saddleScale c := by
  have ht := b.pos
  have hs := saddle_scale_pos c
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2*((c.p:ℝ)*t)),saddle_scale_sq]
  have hh := h.bell_spread b.range t
  rw [div_le_iff₀ (slots_pos c)] at hh
  linarith only [hh,mul_nonneg (sq_nonneg ((c.p:ℝ)*t)) (slots_pos c).le]

theorem BellWindow.distance (b : BellWindow h t A B) :
    ‖A-1‖ ≤ (c.p:ℝ)*t ∧
    saddleScale c*‖A-1‖ ≤ 4/3*((c.p:ℝ)*t)*(waveSD c z x*t) := by
  have hb := h.bell_near b.range.2.1 b.absolute b.pair
  constructor
  · linarith only [hb,h.bell_spread b.range t,b.band,
      mul_le_mul_of_nonneg_right b.narrow b.band]
  rw [← mul_div_assoc,le_div_iff₀ (slots_pos c)] at hb
  apply le_of_mul_le_mul_left _ (saddle_scale_pos c)
  rw [← mul_assoc,← sq,saddle_scale_sq]
  linarith only [hb,mul_le_mul_of_nonneg_right b.width b.coord]

end Patterns.Weighted.AxisFlow
