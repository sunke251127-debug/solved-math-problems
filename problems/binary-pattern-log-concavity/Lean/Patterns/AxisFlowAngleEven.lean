import Patterns.AxisFlowAngleFree

/-!
# Widths where the free factor suffices

At width two the loss is the monomer mean.
At larger widths the additional powers of x in
the dimer weight suppress the residual variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_two (hx : 0 < x) (hu : x ≤ 1/1000) (he : 0 < e) (hf : e < 1) :
    angleExtra 2 x e ≤ phaseVar x/10 := by
  have hh : x < 1 := by linarith only [hu]
  have hg := Density.geom_pos hx hh
  have hm := (angle_geo_range hx hu).2.2
  have ht := pow_le_pow_left₀ (Density.mean_nonneg (by decide : 0 < 2) hx hh)
    (Density.mean_le_geom (by decide : 0 < 2) hx hh) 2
  have hv : e*(1-e^2) ≤ 1 := by linarith only [hf,pow_nonneg he.le 3]
  have hd : saddleLoss 2 x = -Density.mean 2 x := by
    norm_num [saddleLoss,Density.cost]
  rw [angleExtra,hd,neg_sq,phaseVar]
  linarith only [ht,hg,mul_le_mul_of_nonneg_left hm hg.le,
    mul_le_mul_of_nonneg_right hv (sq_nonneg (Density.mean 2 x))]

theorem angle_large_factor (hp : 4 ≤ p) (hw : p ≤ 54)
    (hx : 0 < x) (hu : x ≤ 1/1000000000) :
    x^(p-2)*((p:ℝ)/2)^2 ≤ 4*x^2 := by
  by_cases hl : p=4
  · subst p
    norm_num <;> linarith
  have h₁ := pow_le_pow_of_le_one hx.le (by linarith only [hu] : x ≤ 1)
    (show 3 ≤ p-2 by omega)
  have h₂ : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  have h₃ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (p:ℝ)/2)
    (by linarith only [h₂] : (p:ℝ)/2 ≤ 27) 2
  linarith only [mul_le_mul h₁ h₃ (sq_nonneg _) (by positivity),sq_nonneg x,
    mul_le_mul_of_nonneg_right hu (sq_nonneg x)]

end Patterns.Weighted.AxisFlow
