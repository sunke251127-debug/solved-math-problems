import Patterns.AxisFlowFramePower

/-!
# The real normalization in the moving frame

The common geometric scale converts the mass on
the left to the mass at the central score.
Separate the small orientation factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def frameEdge (c : Center) (z x : ℝ) :=
  1+(boundary c:ℝ)/Density.root c.p z x

theorem SaddlePoint.frame_edge (h : SaddlePoint c z x) : 1 ≤ frameEdge c z x := by
  have hr := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  exact le_add_of_nonneg_right (by positivity)

theorem SaddlePoint.frame_mass (h : SaddlePoint c z x) :
    (waveMass c z x c.k:ℂ) =
      (Density.base c.p z x:ℂ)*arcFree (orderAt c-1) (offset c) x*
        (Density.root c.p z x:ℂ)^(slotsAt c-1)*frameEdge c z x := by
  have hk := c.hk
  have he := wave_mass_next c z h.center.1.1 h.center.1.2 (c.k-1)
  rw [Nat.sub_add_cancel hk] at he
  rw [he,waveMass,waveCeiling,show c.k-1+degreeShift c = orderAt c-1 by
    unfold orderAt; omega,show c.k-1+rowShift c = slotsAt c-1 by unfold slotsAt; omega]
  change (↑(Density.base c.p z x*(‖arcFree (orderAt c-1) (offset c) (x:ℂ)‖*
    (Density.root c.p z x^(slotsAt c-1)*frameEdge c z x))):ℂ) = _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,frame_free_real h.center.1.1 h.center.1.2]
  ring

theorem SaddlePoint.frame_identity (h : SaddlePoint c z x) (t : ℝ) (A : ℂ) :
    (Density.base c.p z x:ℂ)*wavePower c (c.k-1) (arcPoint x t) (phaseNative c.p x z t A)*
        arcPhase c.n t*frameEdge c z x =
      (waveMass c z x c.k:ℂ)*framePower c x z t A := by
  rw [mul_assoc (Density.base c.p z x:ℂ) (wavePower _ _ _ _) _,h.frame_power,h.frame_mass]
  ring

theorem SaddlePoint.frame_y (h : SaddlePoint c z x) (t : ℝ) (A : ℂ) :
    waveG (arcPoint x t)*phaseNative c.p x z t A/Density.base c.p z x =
      A*phaseUnit (AxisPressure.speed c.p z x*t) := by
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).ne'
  have hg := Complex.ofReal_ne_zero.mpr (Density.geom_pos h.center.1.1 h.center.1.2).ne'
  have ht := frame_step_back (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight t A
  apply mul_right_cancel₀ (show frameClock c.p x z t ≠ 0 from frame_unit_ne _)
  rw [mul_assoc A,mul_comm (phaseUnit _),frame_clock_mul,mul_one,Density.base,
    Complex.ofReal_mul]
  unfold phaseFree at ht
  field_simp at ht ⊢
  linear_combination ht

end Patterns.Weighted.AxisFlow
