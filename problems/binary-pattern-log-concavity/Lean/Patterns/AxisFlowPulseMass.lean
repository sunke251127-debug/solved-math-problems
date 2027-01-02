import Patterns.AxisFlowPulseSource

/-!
# A positive normalizing constant

The origin of the leading branch has amplitude
one after division by this mass. The same mass
also normalizes the combined three-row expression.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

def pulseGain (p : ℕ) (x z : ℝ) := 1+waveRatio (Density.share p x z)

def pulseMass (c : Center) (z x : ℝ) := waveMass c z x c.k/pulseGain c.p x z

theorem pulse_gain (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    1 < pulseGain p x z ∧ pulseGain p x z < 2 := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  obtain ⟨hl,ht⟩ := wave_ratio_range he hf
  unfold pulseGain
  constructor <;> linarith only [hl,ht]

theorem pulse_edge (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    1 ≤ frameEdge c z x := by
  have hr := wave_root_pos (show 0 < c.p from c.hp) hx hu hz
  exact le_add_of_nonneg_right (by positivity)

theorem pulse_positive (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    0 < pulseMass c z x := by
  have hp : 0 < c.p := c.hp
  have hb := wave_root_pos hp hx hu hz
  have hn : (1:ℂ)-(x:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
  apply div_pos _ (zero_lt_one.trans (pulse_gain hp hx hu hz).1)
  apply mul_pos _ (wave_ceiling_pos hb _ _)
  rw [norm_pos_iff,arcFree]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))
    (div_ne_zero one_ne_zero (pow_ne_zero _ hn))

theorem pulse_mass (c : Center) (z : ℝ) (hx : 0 < x) (hu : x < 1) :
    (waveMass c z x c.k:ℂ) =
      (Density.base c.p z x:ℂ)*arcFree (orderAt c-1) (offset c) x*
        (Density.root c.p z x:ℂ)^(slotsAt c-1)*frameEdge c z x := by
  have hk := c.hk
  have he := wave_mass_next c z hx hu (c.k-1)
  rw [Nat.sub_add_cancel hk] at he
  rw [he,waveMass,waveCeiling,show c.k-1+degreeShift c = orderAt c-1 by
    unfold orderAt; omega,show c.k-1+rowShift c = slotsAt c-1 by unfold slotsAt; omega]
  change (↑(Density.base c.p z x*(‖arcFree (orderAt c-1) (offset c) (x:ℂ)‖*
    (Density.root c.p z x^(slotsAt c-1)*frameEdge c z x))):ℂ) = _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,frame_free_real hx hu]
  ring

end Patterns.Weighted.AxisFlow
