import Patterns.AxisFlowHighTangent

/-!
# Two elementary exponential comparisons

Use a quadratic lower bound to cover the corrected
weight. On the interval up to 0.45 the degree-two
Taylor sum and its remainder give a matching upper
bound with coefficient 0.6.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highTilt (b : ℝ) := b+27/50*b^2

theorem high_cover (hb : 0 ≤ b) (hu : b ≤ 1/100) :
    1 ≤ (1-b)*Real.exp (highTilt b) := by
  have ht : b ≤ highTilt b := by unfold highTilt; linarith only [sq_nonneg b]
  have hg : 1+b+103/100*b^2 ≤ Real.exp (highTilt b) := by
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg (hb.trans ht))
    have hm := pow_le_pow_left₀ hb ht 2
    unfold highTilt at hm ⊢
    linarith only [hm,sq_nonneg b]
  linarith only [mul_le_mul_of_nonneg_left hg (by linarith only [hu] : 0 ≤ 1-b),
    mul_le_mul_of_nonneg_right hu (sq_nonneg b),sq_nonneg b]

theorem high_exp (hx : 0 ≤ x) (hu : x ≤ 9/20) :
    Real.exp x ≤ 1+x+3/5*x^2 := by
  have hh := Real.exp_bound' hx (by linarith only [hu]) (by decide : 0 < (3:ℕ))
  norm_num [sum_range_succ,Nat.factorial] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hu (sq_nonneg x)]

theorem high_tilt (hb : 0 ≤ b) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hs : 18*e ≤ t) (hh : b=e/2*(1-11/25*t)) :
    2*highTilt b ≤ e*(1-17/40*t) := by
  have hu : b ≤ e/2 := by linarith only [hh,mul_nonneg he ht]
  have hv : b ≤ t/36 := by linarith only [hu,hs]
  unfold highTilt
  linarith only [hh,mul_le_mul hu hv hb (by positivity)]

end Patterns.Weighted.AxisFlow
