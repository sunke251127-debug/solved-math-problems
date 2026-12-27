import Patterns.AxisFlowThinLabels

/-!
# Relative size of the second rotated root

Near a zero share the separate modulus bounds
become ineffective. The product of the moduli
and the position of the larger root give a
bound on their ratio instead.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_ratio_cost (he : 0 < e) :
    (1+19/10*e)*waveRatio e ≤ 1-e/50 := by
  rw [waveRatio,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he,sq_nonneg e]

theorem BranchPair.thin_ratio (h : BranchPair (waveRatio e) Z Y W)
    (he : 0 < e) (hf : e < 1) (hz : ‖Z-1‖ ≤ 1/200) :
    ‖W‖ ≤ thinRatio e*‖Y‖ := by
  have hd : 1-waveRatio e ≤ 2*e := by
    rw [sub_le_comm,waveRatio,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg e]
  have hl := h.increase.1.trans (mul_le_mul hd hz (norm_nonneg _) (by positivity))
  have ht := norm_sub_norm_le (1:ℂ) Y
  rw [norm_one,norm_sub_rev] at ht
  have hy : 0 < ‖Y‖ := by linarith only [ht,hl,hf]
  have hh : 1-e/50 ≤ ‖Y‖^2 := by
    linarith only [ht,hl,sq_nonneg (‖Y‖-1)]
  rw [thinRatio,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hy
  rw [← mul_assoc,h.norms.1,mul_comm (waveRatio e),← sq]
  exact (thin_ratio_cost he).trans hh

end Patterns.Weighted.AxisFlow
