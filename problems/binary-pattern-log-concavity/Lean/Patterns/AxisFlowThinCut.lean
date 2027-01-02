import Patterns.AxisFlowThinPoint

/-!
# Geometric attenuation at a hundredth of the reciprocal width

The same chord bound controls the free factor
at the shorter cutoff. The squared chord loses
less than one tenth of the small-angle value.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinAngle (p : ℕ) := (1/100)/(p:ℝ)

theorem thin_angle (hp : 55 ≤ p) : 0 < thinAngle p ∧ thinAngle p ≤ π := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hz : 0 < (p:ℝ) := by linarith only [hh]
  rw [thinAngle]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hz]
  linarith only [hh,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hz.le]

theorem thin_angle_eq (hp : 0 < p) : (p:ℝ)*thinAngle p=1/100 :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hp).ne'

theorem thin_chord (hp : 55 ≤ p) : 9/100000 ≤ ellipseChord p (thinAngle p)^2*(p:ℝ)^2 := by
  have hh := (by omega : 0 < p)
  have hc := mul_le_mul_of_nonneg_right
    (ellipse_chord_cube hh (thin_angle hp).1.le) (Nat.cast_nonneg p)
  rw [thin_angle_eq hh,mul_assoc,mul_comm (thinAngle p),thin_angle_eq hh] at hc
  rw [← mul_pow]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc 2)

theorem thin_reciprocal (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1) :
    waveCut x (thinAngle p)^2*(1+(9/100000)/outerScale p x) ≤ 1 := by
  have hv := outer_var_pos hx hu
  have hh := (by omega : 0 < p)
  have hn := outer_scale_pos hh hx hu
  have hl : (p:ℝ)*thinAngle p ≤ 2*π := by
    rw [thin_angle_eq hh]
    linarith only [Real.pi_gt_three]
  apply le_trans _ (ellipse_free_le hh hx hu (thin_angle hp).1.le hl)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add le_rfl
  rw [div_le_iff₀ hn,outerScale,mul_assoc,mul_div_cancel₀ _ hv.ne']
  exact thin_chord hp

end Patterns.Weighted.AxisFlow
