import Patterns.AxisFlowFarShort

/-!
# A lower bound uniform in the saddle radius

Pair the first p − 1 powers around the midpoint
and retain the last power. A tangent bound for
that power and one completed square give a loss
at most 1/9 throughout the high-weight range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_square (hp : 18 ≤ a) (u : ℝ) :
    a-1/9 ≤ a-1+a*(a-1)*(a-2)*u^2/24+(1+a/2*u) := by
  have hh : 3/4*a^2 ≤ (a-1)*(a-2) := by
    linarith only [sq_nonneg (a-18),hp]
  apply le_of_mul_le_mul_left _ (show 0 < a by linarith only [hp])
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (a*u)),sq_nonneg (a^2*u+8),hp]

theorem far_words (hp : 18 ≤ p) (hx : 0 < x) (hu : x < 1) :
    thinCenter p x*((p:ℝ)-1/9) ≤ Density.words p x := by
  have hn : 1 ≤ p := by omega
  have hh : ∑ j ∈ range (p-1), thinTerm p x j ≤ ∑ j ∈ range (p-1), x^(j+1) := by
    apply reflection_le
    intro i hi
    have he := mem_range.mp hi
    exact thin_pair hx (by omega)
  have ht : (∑ j ∈ range (p-1), x^(j+1))+x^((p-1)+1)=Density.words p x := by
    rw [← sum_range_succ (f:=fun j => x^(j+1)),Nat.sub_add_cancel hn]
    simpa only [zero_add,pow_zero,one_mul] using words_sum hx hu p 0
  rw [thin_sum,Nat.cast_sub hn,Nat.cast_one] at hh
  rw [Nat.sub_add_cancel hn,← thin_center_sq hx p] at ht
  have he : 1+(p:ℝ)/2*Real.log x ≤ thinCenter p x := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have ha : (18:ℝ) ≤ p := by exact_mod_cast hp
  have hb : 0 ≤ thinCenter p x := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (far_square ha (Real.log x)) hb,
    mul_le_mul_of_nonneg_left he hb,hh,ht]

end Patterns.Weighted.AxisFlow
