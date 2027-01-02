import Patterns.AxisFlowBellExclude
import Patterns.AxisFlowOuterSinh
import Patterns.AxisFlowReflected
import Patterns.AxisFlowGeoEval
import Patterns.AxisPressureLoss

/-!
# A quadratic correction from opposite powers

The pair of powers with exponents i and p−i has
geometric mean x^(p/2). The quadratic term in
the logarithmic distance improves that bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_cosh (t : ℝ) : 2+t^2 ≤ Real.exp t+Real.exp (-t) := by
  have hs : (t/2)^2 ≤ Real.sinh (t/2)^2 := by
    rcases le_total 0 (t/2) with h|h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
    have ht := pow_le_pow_left₀ (neg_nonneg.mpr h)
      (neg_le_neg (Real.sinh_le_self_iff.mpr h)) 2
    simpa only [neg_sq] using ht
  have h := Real.cosh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring, Real.cosh_sq',Real.cosh_eq] at h
  linarith only [h,hs]

def thinCenter (p : ℕ) (x : ℝ) := Real.exp ((p:ℝ)/2*Real.log x)

def thinTerm (p : ℕ) (x : ℝ) (j : ℕ) :=
  thinCenter p x*(1+(((j:ℝ)+1-(p:ℝ)/2)*Real.log x)^2/2)

theorem thin_pair (hx : 0 < x) (h : i+j+2=p) :
    thinTerm p x i+thinTerm p x j ≤ x^(i+1)+x^(j+1) := by
  have he : (i:ℝ)+j+2=p := by exact_mod_cast h
  let t := ((i:ℝ)+1-(p:ℝ)/2)*Real.log x
  have hi : thinCenter p x*Real.exp t=x^(i+1) := by
    rw [thinCenter,← Real.exp_add,show (p:ℝ)/2*Real.log x+t =
      ((↑(i+1 : ℕ)):ℝ)*Real.log x by push_cast; unfold t; ring,
      Real.exp_nat_mul,Real.exp_log hx]
  have hj : ((j:ℝ)+1-(p:ℝ)/2)*Real.log x= -t := by
    unfold t
    linarith only [congrArg (fun y : ℝ => y*Real.log x) he]
  have hj' : thinCenter p x*Real.exp (-t)=x^(j+1) := by
    rw [← hj,thinCenter,← Real.exp_add,show (p:ℝ)/2*Real.log x+
      ((j:ℝ)+1-(p:ℝ)/2)*Real.log x=((↑(j+1 : ℕ)):ℝ)*Real.log x by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log hx]
  rw [← hi,← hj',thinTerm,thinTerm,hj,neg_sq,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact le_trans (by unfold t; linarith only []) (thin_cosh t)

end Patterns.Weighted.AxisFlow
