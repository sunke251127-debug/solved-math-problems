import Patterns.AxisFlowOuterScale
import Patterns.AxisFlowEllipseCube

/-!
# Geometric damping at two divided by the width

Use the chord of a single step, retaining a
rational lower bound on its squared length.
Only the free geometric variance is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def outerAngle (p : ℕ) := 2/(p:ℝ)

theorem outer_angle (hp : 55 ≤ p) : 0 < outerAngle p ∧ outerAngle p ≤ π := by
  have hh : 55 ≤ (p:ℝ) := by exact_mod_cast hp
  have hz : 0 < (p:ℝ) := by linarith only [hh]
  rw [outerAngle]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hz]
  linarith only [hh,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hz.le]

theorem outer_chord (hp : 55 ≤ p) :
    199/100 ≤ ellipseChord 1 (outerAngle p)*p := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hz : 0 < (p:ℝ) := by linarith only [hh]
  have he := mul_le_mul_of_nonneg_right
    (ellipse_chord_cube (by decide : 0 < 1) (outer_angle hp).1.le) hz.le
  rw [Nat.cast_one,one_mul,mul_assoc,outerAngle,div_mul_cancel₀ _ hz.ne'] at he
  have hl : (2:ℝ)/p ≤ 1/20 := by
    rw [div_le_iff₀ hz]
    linarith only [hh]
  unfold outerAngle
  linarith only [he,pow_le_pow_left₀ (by positivity) hl 2]

theorem outer_cosine (hp : 55 ≤ p) :
    39/10 ≤ 2*(1-Real.cos (outerAngle p))*(p:ℝ)^2 := by
  have hh := pow_le_pow_left₀ (by norm_num) (outer_chord hp) 2
  rw [mul_pow] at hh
  obtain ⟨ha,hb⟩ := outer_angle hp
  have he := ellipse_cosine (by decide : 0 < 1) ha.le
    (by rw [Nat.cast_one,one_mul]; linarith only [hb,Real.pi_pos])
    (u:=1) (by norm_num)
  rw [one_pow,mul_one,one_mul] at he
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg (p:ℝ))]

theorem outer_reciprocal (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1) :
    waveCut x (outerAngle p)^2*(1+(39/10)/outerScale p x) ≤ 1 := by
  have hv := outer_var_pos hx hu
  have hn := outer_scale_pos (by omega : 0 < p) hx hu
  refine le_trans ?_ (ellipse_free_eq hx hu (outerAngle p)).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add le_rfl
  rw [div_le_iff₀ hn,outerScale,mul_assoc,mul_div_cancel₀ _ hv.ne']
  exact outer_cosine hp

end Patterns.Weighted.AxisFlow
