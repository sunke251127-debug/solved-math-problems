import Patterns.AxisFlowPulseIntegral

/-!
# Attenuation of the normalized recurrence

At an arbitrary angle, bound the original tile
value by its positive majorant. Each site then
contributes one copy of the geometric decay.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem pulse_value_norm (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (j : ℕ) (t : ℝ) :
    ‖waveValue (phaseLinear c.p x (Density.share c.p x z) t)
      (phaseConstant c.p x (Density.share c.p x z) t) (pulseBoundary c z x t) j‖ ≤
      waveCut x t^j*frameEdge c z x := by
  have hp : 0 < c.p := c.hp
  have hv := (wave_budget hp hx hu hz (arc_norm hx.le t)).value_bound (boundary c) j
  rw [phase_linear_eq hp hx hu hz,phase_constant_eq hp hx hu hz,pulseBoundary,
    pulse_scale,norm_mul]
  apply (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
  rw [norm_pow,phase_scale_norm hp hx hu hz,waveCeiling,← mul_assoc,← mul_pow,
    div_mul_cancel₀ _ (wave_root_pos hp hx hu hz).ne']
  exact le_rfl

theorem pulse_poly_norm (hw : 0 ≤ w) (hl : w ≤ 1) (hd : 0 ≤ d) (hr : 1 ≤ R)
    (hb : 0 ≤ b) (ht : b ≤ 2) (hu : ‖U‖ = 1)
    (h : ∀ i : ℕ, ‖waveValue S Z T i‖ ≤ w^i*d) (j : ℕ) :
    ‖pulsePoly j R b U S Z T‖ ≤ 4*R*(w^j*d) := by
  have hs (i : ℕ) (hi : j ≤ i) : ‖waveValue S Z T i‖ ≤ w^j*d :=
    (h i).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw hl hi) hd)
  have hx : 0 ≤ R := by linarith only [hr]
  have hm : ‖(2:ℂ)*R-b‖ ≤ 2*R := by
    rw [show (2:ℂ)*R-b=↑(2*R-b) by push_cast <;> rfl,Complex.norm_of_nonneg
      (by linarith only [ht,hr] : 0 ≤ 2*R-b)]
    exact sub_le_self _ hb
  unfold pulsePoly
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,norm_neg,norm_pow,hu,one_pow,mul_one,Complex.norm_of_nonneg hx]
  have hh := mul_le_mul hm (hs (j+1) (by omega)) (norm_nonneg _) (by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left (h j) hx,
    mul_le_mul_of_nonneg_left (hs (j+2) (by omega)) hx]

end Patterns.Weighted.AxisFlow
