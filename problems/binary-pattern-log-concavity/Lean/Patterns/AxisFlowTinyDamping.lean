import Patterns.AxisFlowTinyRoot
import Patterns.AxisFlowBellPower

/-!
# Two decay rates in the central region

At standardized distances up to eight the exponent can
be taken to be 3/8 per unit of variance. Up to sixteen
the weaker constant 13/50 suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_damping (hv : 0 ≤ v) (hu : v ≤ 1/10^14)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ (t/2+1/1000000)*v) :
    ‖A‖ ≤ 1-(1/2-t/2-1/1000000)*v ∧
      ‖A-(Real.exp (-(v/2)):ℂ)‖ ≤ (t/2+1/10000)*v := by
  have he : A = (A-1+↑(v/2:ℝ))+(↑(1-v/2:ℝ):ℂ) := by
    push_cast
    ring
  have hn := norm_add_le (A-1+↑(v/2:ℝ)) (↑(1-v/2:ℝ):ℂ)
  rw [← he,Complex.norm_of_nonneg (by linarith only [hu] : 0 ≤ 1-v/2)] at hn
  refine ⟨by linarith only [hn,ha],?_⟩
  have hh := norm_sub_le (A-1+↑(v/2:ℝ)) ((Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ))
  rw [show A-1+↑(v/2:ℝ)-((Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ)) =
    A-(Real.exp (-(v/2)):ℂ) by ring] at hh
  linarith only [hh,ha,bell_exp hv,mul_le_mul_of_nonneg_right hu hv,hv]

theorem tiny_decay (hr : 26 ≤ r) (hv : 0 ≤ v) (he : (r:ℝ)*v = u^2)
    (ha : ‖A‖ ≤ 1-(1/2-t/2-1/1000000)*v) (ht : t ≤ 16/34) :
    ‖A^(r-1)‖ ≤ Real.exp (-(u^2/4)) := by
  have hl : (26:ℝ) ≤ r := by exact_mod_cast hr
  have hh : ‖A‖ ≤ 1-13/50*v := by
    linarith only [ha,mul_le_mul_of_nonneg_right ht hv,hv]
  rw [norm_pow]
  exact angle_power (by omega) hh (norm_nonneg _)
    (by linarith only [he,mul_le_mul_of_nonneg_right hl hv])

theorem tiny_damped_power (hr : 9 ≤ r) (hv : 0 ≤ v) (he : (r:ℝ)*v = u^2) :
    Real.exp (-(3/8)*v)^(r-1) ≤ bellWeight u := by
  rw [← Real.exp_nat_mul,bellWeight,Real.exp_le_exp,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one]
  have hl : (9:ℝ) ≤ r := by exact_mod_cast hr
  linarith only [he,mul_le_mul_of_nonneg_right hl hv]

end Patterns.Weighted.AxisFlow
