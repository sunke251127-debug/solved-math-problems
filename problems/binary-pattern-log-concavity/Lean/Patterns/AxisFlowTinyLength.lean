import Patterns.AxisFlowCircleBudget
import Patterns.AxisFlowBellTile
import Patterns.AxisFlowBellFreeMass

/-!
# A short bound for the third absolute moment

At radii up to a billionth the length-two single
is the only summand of order x². All longer tiles
fit in a single term of order x³ per position.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_mean (hp : 0 < p) (hx : 0 < x) (hu : x ≤ 1/1000000000) :
    0 ≤ Density.mean p x ∧ Density.mean p x ≤ 2*x := by
  have hh : x < 1 := by linarith only [hu]
  refine ⟨Density.mean_nonneg hp hx hh,(Density.mean_le_geom hp hx hh).trans ?_⟩
  rw [Density.geom,div_le_iff₀ (sub_pos.mpr hh)]
  linarith only [hx,mul_le_mul_of_nonneg_right hu hx.le]

theorem tiny_length (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hj : j < p) : |phaseLength p x j|^3*x^(j+1) ≤
      (54:ℝ)^3*x^3+if j=1 then x^2 else 0 := by
  obtain ⟨hl,hh⟩ := tiny_mean hp hx hu
  by_cases h₀ : j=0
  · subst j
    have he : |phaseLength p x 0| ≤ 2*x := by
      rw [phaseLength,Nat.cast_zero,abs_le]
      constructor <;> linarith only [hl,hh,hx]
    rw [if_neg (by decide : ¬ (0:ℕ)=1),add_zero,pow_one]
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 3) hx.le
    linarith only [h₁,pow_nonneg hx.le 3,
      mul_le_mul_of_nonneg_right hu (pow_nonneg hx.le 3)]
  by_cases h₁ : j=1
  · subst j
    have he : |phaseLength p x 1| ≤ 1 := by
      rw [phaseLength,Nat.cast_one,abs_le]
      constructor <;> linarith only [hl,hh,hu]
    rw [if_pos rfl]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ (abs_nonneg _) he)
  have ht : (j:ℝ) ≤ 54 := by exact_mod_cast (show j ≤ 54 by omega)
  have he : |phaseLength p x j| ≤ 54 := by
    rw [phaseLength,abs_le]
    constructor <;> linarith only [ht,hl,hh,hu,Nat.cast_nonneg (α:=ℝ) j]
  rw [if_neg h₁,add_zero]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he _)
    (pow_le_pow_of_le_one hx.le (by linarith only [hu]) (by omega)) (by positivity) (by positivity)

end Patterns.Weighted.AxisFlow
