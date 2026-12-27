import Patterns.AxisFlowProfileSteps

/-!
# A rational lower bound on the upper branch

Keep the first variation away from the infinite
activity value. This estimate only needs the range
where the squared index times the coordinate is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem fraction_raise (hy : y ∈ Icc (0:ℝ) 1) (hx : 1 ≤ x)
    (h : x^2*y ≤ 4) (ha : 0 ≤ a) (hb : 4+(x-1)*x*y ≤ 4*x*a) :
    4+(x+1)*x*y ≤ 4*(x+1)*step y a := by
  have ht : 0 ≤ 4-(x+1)*y := by
    by_cases hl : x ≤ 3
    · linarith only [mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ x+1 by linarith),hl]
    have hu : x+1 ≤ x^2 := by nlinarith only [lt_of_not_ge hl,sq_nonneg (x-3)]
    linarith only [h,mul_le_mul_of_nonneg_right hu hy.1]
  have hu := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (show 0 ≤ x by linarith) hy.1)
  rw [step,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb ht,hu,hy.1,mul_nonneg (sq_nonneg y)
    (show 0 ≤ x by linarith)]

theorem upper_floor (hy : y ∈ Icc (0:ℝ) 1) (h : (j:ℝ)^2*y ≤ 4) :
    4+((j:ℝ)+1)*j*y ≤ 4*((j:ℝ)+1)*upper j y := by
  induction j with
  | zero => norm_num [upper]
  | succ i ih =>
    rw [Nat.cast_succ] at h ⊢
    have hh := ih ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)) (by linarith : (i:ℝ) ≤ i+1) 2) hy.1).trans h)
    rw [upper]
    exact fraction_raise hy (by linarith : 1 ≤ (i:ℝ)+1) h (upper_mem hy i).1
      (by linarith only [hh])

theorem profile_floor (hy : y ∈ Icc (0:ℝ) 1) (hj : 50 ≤ j) (hw : 10*(p+2) ≤ j)
    (hp : 0 ≤ profile p j y) : 11/10 ≤ (j:ℝ)*lower j y := by
  have hj' : (50:ℝ) ≤ j := by exact_mod_cast hj
  have hw' : 10*((p:ℝ)+2) ≤ j := by exact_mod_cast hw
  have he := profile_width hy (by omega : 1 ≤ j) hp
  have ht : (j:ℝ)*upper j y ≤ j*lower j y + 1/5 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (j:ℝ))
    linarith only [he,hw']
  by_contra! hh
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (lower_mem hy j).1
  have ha : (j:ℝ)^2*y ≤ 4 := by
    rw [← paired hy j]
    linarith only [mul_le_mul_of_nonneg_left ht hl,
      mul_le_mul hh.le (by linarith : (j:ℝ)*lower j y + 1/5 ≤ 13/10)
        (by linarith) (by norm_num)]
  have h₀ := upper_floor hy ha
  conv at h₀ =>
    lhs
    rw [← paired hy j]
  have h₁ : 49/50 ≤ (j:ℝ)*upper j y*(1-j*lower j y/4) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
    linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) j),hj']
  linarith only [h₁,mul_le_mul_of_nonneg_right ht
    (by linarith only [hh] : 0 ≤ 1-(j:ℝ)*lower j y/4),
    sq_nonneg ((j:ℝ)*lower j y-11/10),hh]

end Patterns.Weighted.AxisFlow
