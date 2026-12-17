import Patterns.ParityCutoff

/-! Closed forms at the first two nontrivial stationary points. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

theorem peak_one : peak 1=(3-Real.sqrt 5)/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have ht := Real.sqrt_nonneg 5
  let q : ℝ := (3-Real.sqrt 5)/2
  have he : q^2-3*q+1=0 := by unfold q; nlinarith
  symm
  apply (peak_iff (show 0 ≤ q by unfold q; nlinarith) (show q ≤ 1 by unfold q; nlinarith)).mp
  rw [show equation 1 q=(q+1)^3*(q^2-3*q+1) by norm_num [equation]; ring,he,mul_zero]

theorem peak_two : peak 2=Real.sqrt (2-Real.sqrt 3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have ht := Real.sqrt_nonneg 3
  let q : ℝ := Real.sqrt (2-Real.sqrt 3)
  have hu : q^2=2-Real.sqrt 3 := Real.sq_sqrt (by nlinarith)
  have he : q^4-4*q^2+1=0 := by rw [show q^4=(q^2)^2 by ring,hu]; nlinarith
  symm
  apply (peak_iff (show 0 ≤ q from Real.sqrt_nonneg _) (show q ≤ 1 by nlinarith)).mp
  rw [show equation 2 q=2*(q^2+1)*(q^4-4*q^2+1) by norm_num [equation]; ring,he,mul_zero]

theorem penalty_one : penalty 1=1/4 := by
  let q := peak 1
  have hq : 0 ≤ q := peak_nn _
  have he : q^2-3*q+1=0 := by
    unfold q
    rw [peak_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  change q^1*(1-q^2)^2/(1+q^1*q^2)^2=1/4
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith only [show -(q+1)^2*(q^2-3*q+1)^2=0 by rw [he]; ring]

theorem penalty_two : penalty 2=1/8 := by
  let q := peak 2
  have hq : 0 ≤ q := peak_nn _
  have he : q^4-4*q^2+1=0 := by
    unfold q
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    rw [show (peak 2)^4=((peak 2)^2)^2 by ring,peak_two,Real.sq_sqrt (by nlinarith)]
    nlinarith
  change q^2*(1-q^2)^2/(1+q^2*q^2)^2=1/8
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith only [show -(q^4-4*q^2+1)^2=0 by rw [he]; ring]

theorem first_values :
    bound false false 1=4/3 ∧ bound false true 1=5/4 ∧
    bound true false 1=5/4 ∧ bound true true 1=6/5 ∧ bound false false 2=33/20 := by
  norm_num [bound,sharp,worst,size,baseRatio,penalty_zero,penalty_one,penalty_two]

theorem mixed_first_ratio : optimalLength false true 1=1/Real.sqrt 5 := by
  norm_num [optimalLength,lengthRatio,chosen,sgn,size,peak_one,fraction]
  have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hu := Real.sqrt_nonneg 5
  have hp : 0 < 1+(3-Real.sqrt 5)/2 := by nlinarith
  rw [← one_div,div_eq_div_iff hp.ne' (by positivity)]
  nlinarith

end Patterns.Parity
