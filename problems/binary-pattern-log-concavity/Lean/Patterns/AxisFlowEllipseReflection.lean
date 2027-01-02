import Patterns.AxisFlowEllipseChord
import Patterns.AxisFlowReflected

/-!
# The sign of the sine average

Use the decreasing geometric weights. Pair j with
p minus j, temporarily adding a zero remainder at
the left endpoint to balance the two ends.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

def ellipseExcess (p : ℕ) (t : ℝ) (j : ℕ) :=
  Real.sin (((p:ℝ)/2-j)*t)-ellipseChord p t*((p:ℝ)/2-j)

theorem ellipse_excess_zero (hp : 0 < p) (t : ℝ) : ellipseExcess p t 0=0 := by
  rw [ellipseExcess,Nat.cast_zero,sub_zero,ellipse_chord_end hp,sub_self]

theorem ellipse_reflect (h : i+j=p) (t : ℝ) :
    ellipseExcess p t j= -ellipseExcess p t i := by
  have he : (i:ℝ)+j=p := by exact_mod_cast h
  have hh : (p:ℝ)/2-j= -((p:ℝ)/2-i) := by linarith only [he]
  rw [ellipseExcess,ellipseExcess,hh,neg_mul,Real.sin_neg]
  ring

theorem ellipse_low_first (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) (h : i+j=p) (hi : i ≤ j) :
    0 ≤ ellipseExcess p t i*x^i+ellipseExcess p t j*x^j := by
  have he : (i:ℝ)+j=p := by exact_mod_cast h
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hi
  have hv : 0 ≤ ellipseExcess p t i := sub_nonneg.mpr
    (ellipse_chord hp ht hl (by linarith only [he,hh] : 0 ≤ (p:ℝ)/2-i)
      (sub_le_self _ (Nat.cast_nonneg _)))
  rw [ellipse_reflect h]
  linarith only [mul_nonneg hv (sub_nonneg.mpr (pow_le_pow_of_le_one hx.le hu.le hi))]

theorem ellipse_excess_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    0 ≤ ∑ j ∈ range p, ellipseExcess p t (j+1)*x^(j+1) := by
  have hh : (∑ _ ∈ range (p+1), (0:ℝ)) ≤
      ∑ j ∈ range (p+1), ellipseExcess p t j*x^j := by
    apply reflection_le
    intro j hj
    have hv := mem_range.mp hj
    rw [zero_add]
    rcases le_total j (p+1-1-j) with hi|hi
    · exact ellipse_low_first hp hx hu ht hl (by omega) hi
    rw [add_comm]
    exact ellipse_low_first hp hx hu ht hl (by omega) hi
  rw [sum_const_zero,sum_range_succ',ellipse_excess_zero hp,zero_mul,add_zero] at hh
  exact hh

end Patterns.Weighted.AxisFlow
