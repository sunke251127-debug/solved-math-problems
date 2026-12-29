import Patterns.AxisFlowFarLevel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A secant bound for the exponential

A cubic comparison at one third suffices for
all the exponential errors below.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_third : Real.exp (1/3) ≤ 7/5 := by
  by_contra! hh
  have ht := pow_le_pow_left₀ (by norm_num) hh.le 3
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,show (3:ℝ)*(1/3)=1 by norm_num] at ht
  linarith only [ht,Real.exp_one_lt_d9]

theorem far_secant (hq : 0 ≤ q) (hu : q ≤ 1/3) :
    Real.exp q ≤ 1+6/5*q := by
  have hs := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1/3:ℝ))
    (show 0 ≤ 1-3*q by linarith only [hu]) (show 0 ≤ 3*q by positivity)
    (by ring)
  simp only [smul_eq_mul,Real.exp_zero] at hs
  rw [show (1-3*q)*0+3*q*(1/3)=q by ring] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left far_third hq]

theorem far_offset (hp : 18 ≤ a) (hL : 431/500 < L) (hv : 40 ≤ v)
    (ht : v*L ≤ 53/25*a) :
    0 ≤ v/(8*a) ∧ v/(8*a) ≤ 1/3 ∧ v/(8*a)*L ≤ 133/500 := by
  have ha : 0 < a := by linarith only [hp]
  have hh : 0 < v := by linarith only [hv]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hL.le hh.le,ht,hp]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [ht,hp]

theorem far_increase (hp : 18 ≤ a) (hL : 431/500 < L) (hv : 40 ≤ v)
    (ht : v*L ≤ 53/25*a) :
    L*Real.exp (v/(8*a)) ≤ L+8/25 := by
  obtain ⟨hh,hu,he⟩ := far_offset hp hL hv ht
  linarith only [mul_le_mul_of_nonneg_left (far_secant hh hu)
    (show 0 ≤ L by linarith only [hL]),he]

end Patterns.Weighted.AxisFlow
