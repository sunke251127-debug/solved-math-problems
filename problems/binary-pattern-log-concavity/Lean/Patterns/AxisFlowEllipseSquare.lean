import Patterns.AxisFlowPhaseMixture

/-!
# A real inequality for a rotated characteristic equation

The two Cartesian coordinates carry different
multipliers. Squaring the coordinate identities
exhibits the loss from the imaginary part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem ellipse_ratio (he : 0 < e) : 1-waveRatio e=e*(1+waveRatio e) := by
  unfold waveRatio
  field_simp
  ring

theorem ellipse_split (he : 0 < e) (hf : e < 1)
    (hl : (waveRatio e)^2 ≤ v) (hu : v ≤ 1) :
    (v-waveRatio e)^2 ≤ e^2*(v+waveRatio e)^2 := by
  let q := waveRatio e
  have hq : 0 < q := (wave_ratio_range he hf).1
  have hs : 1-q=e*(1+q) := ellipse_ratio he
  have hc : 0 ≤ 4*q*(1-v)*(v-q^2) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hl)
  apply le_of_mul_le_mul_left _ (show 0 < (1+q)^2 by positivity)
  change (1+q)^2*(v-q)^2 ≤ (1+q)^2*(e^2*(v+q)^2)
  rw [← mul_assoc,← mul_pow (1+q) e,mul_comm (1+q) e,← hs]
  linarith only [hc]

theorem ellipse_coordinates (he : 0 < e) (hf : e < 1) (hl : (waveRatio e)^2 ≤ v)
    (hu : v ≤ 1) (h : v=x^2+y^2)
    (ha : (1-waveRatio e)*v*u=(v-waveRatio e)*x)
    (hb : (1-waveRatio e)*v*w=(v+waveRatio e)*y) :
    (v-waveRatio e)^2 ≤ (1-waveRatio e)^2*v*(u^2+e^2*w^2) := by
  have hv := (pow_pos (wave_ratio_range he hf).1 2).trans_le hl
  have hs := mul_le_mul_of_nonneg_right (ellipse_split he hf hl hu) (sq_nonneg y)
  apply le_of_mul_le_mul_right _ hv
  calc
    _ = (v-waveRatio e)^2*(x^2+y^2) := by rw [← h]
    _ ≤ ((v-waveRatio e)*x)^2+e^2*((v+waveRatio e)*y)^2 := by linarith only [hs]
    _ = _ := by rw [← ha,← hb]; ring

end Patterns.Weighted.AxisFlow
