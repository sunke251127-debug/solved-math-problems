import Patterns.AxisFlowWaveCircle
import Patterns.AxisFlowSaddleRange

/-!
# Uniform bounds for the chosen marks

At the remaining lengths the loss is at
least three twenty-fifths of the actual width.
This bounds both the constant rate and the
boundary factor independently of the cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.loss_floor (h : SaddlePoint c z x) (hr : h.range) :
    3/25*(c.p:ℝ) ≤ saddleLoss c.p x := by
  have hk := hr.2.1
  exact saddle_loss (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
    (h.center.short hr.2.2.2.1 hr.1 (by omega))

theorem SaddlePoint.geom_bound (h : SaddlePoint c z x) (hr : h.range) :
    1+Density.geom x ≤ (c.p:ℝ) := by
  have hk := hr.2.1
  have hp := hr.1
  have he := saddle_end (by omega : 2 ≤ c.p) h.center.1.1 h.center.1.2 h.weight
  have hu := h.center.short hr.2.2.2.1 hp (by omega)
  linarith only [he,hu,Nat.cast_nonneg (α:=ℝ) c.p]

theorem SaddlePoint.tilt_bound (h : SaddlePoint c z x) (hr : h.range) :
    |saddleTilt c.p x| * c.p ≤ 5 := by
  have hd := h.loss
  rw [saddleTilt,abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < 2*saddleLoss c.p x),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h.loss_floor hr,Nat.cast_nonneg (α:=ℝ) c.p]

theorem SaddlePoint.rate_bound (h : SaddlePoint c z x) (hr : h.range) :
    |waveRate c.p x| ≤ 3 := by
  have hm := Density.mean_nonneg (p:=c.p) c.hp h.center.1.1 h.center.1.2
  have h₀ : 2*(1+Density.mean c.p x) ≤ c.p := by
    have hh := h.loss
    unfold saddleLoss Density.cost at hh
    linarith only [hh]
  rw [waveRate,abs_mul,abs_of_pos (by positivity : 0 < 1+Density.mean c.p x)]
  linarith only [h.tilt_bound hr,mul_le_mul_of_nonneg_left h₀ (abs_nonneg (saddleTilt c.p x))]

theorem SaddlePoint.edge_bound (h : SaddlePoint c z x) (hr : h.range) :
    ‖(waveEdge c z x:ℂ)‖ ≤ 3 := by
  have ht := wave_root_pos (p:=c.p) c.hp h.center.1.1 h.center.1.2 h.weight
  have hb := Nat.cast_nonneg (α:=ℝ) (boundary c)
  rw [Complex.norm_real,Real.norm_eq_abs,waveEdge,abs_div,abs_mul,abs_of_nonneg hb,
    abs_of_pos (by positivity : 0 < Density.root c.p z x+boundary c),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.rate_bound hr) hb,ht]

end Patterns.Weighted.AxisFlow
