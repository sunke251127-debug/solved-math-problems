import Patterns.AxisFlowBroadResidual
import Patterns.AxisFlowBellFree
import Patterns.AxisFlowBellProduct

/-!
# Keeping the real part of a centered remainder

The complex remainder starts in degree three. Its
real part starts one degree later, which is needed
when the density excess is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_unit_re (t : ℝ) : (phaseUnit t).re = Real.cos t := by
  rw [phaseUnit,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

theorem broad_unit_quad (t : ℝ) : |(phaseUnit t-1).re| ≤ t^2/2 := by
  have hh := (Complex.abs_re_le_norm _).trans (phase_quad t)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero] using hh

theorem broad_unit_real (hu : |u| ≤ v) :
    |(bellRem (phaseUnit u) u (u^2)).re| ≤ v^2/24*u^2 := by
  have hh := (Complex.abs_re_le_norm _).trans (tiny_even u)
  rw [Complex.add_re,Complex.sub_re,Complex.add_re,broad_unit_re,broad_unit_re,
    Real.cos_neg,show (2:ℂ).re=(2:ℝ) by norm_num,Complex.ofReal_re] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  simp only [bellRem,Complex.add_re,Complex.sub_re,Complex.one_re,broad_unit_re,
    Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_right hs (sq_nonneg u)]

theorem broad_mul_re (X : ℂ) (a : ℝ) : (X*(a:ℂ)).re = X.re*a := by
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem broad_real_average (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) (hz : x*u+y*v=0)
    (ha : |(bellRem X u w).re| ≤ g*w) (hb : |(bellRem Y v q).re| ≤ g*q) :
    |((x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ)).re| ≤ g*(x*w+y*q) := by
  have he : (x:ℂ)*bellRem X u w+(y:ℂ)*bellRem Y v q =
      (x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ) := by
    have hs' : (x:ℂ)+y=1 := by exact_mod_cast hs
    have hz' : (x:ℂ)*u+y*v=0 := by exact_mod_cast hz
    unfold bellRem
    push_cast
    linear_combination -hs' - Complex.I*hz'
  rw [← he,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
  linarith only [mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_left hb hy]

end Patterns.Weighted.AxisFlow
