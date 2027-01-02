import Patterns.AxisFlowSaddleLoss

/-!
# Subtracting an explicit margin from the squared slope

A cancellation leaves one negative term. Its denominator
depends only on the truncated geometric sum. For width one
the remaining estimate follows directly from the constant
and linear coefficients of the baseline.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

def baseline (p g : ℝ) := (512*(p+2)^2-1+(2048*(p+1)-1)*g)/2048

theorem baseline_pos (ha : 0 ≤ a) (hg : 0 ≤ g) : 0 < baseline a g := by
  unfold baseline
  linarith only [ha,hg,sq_nonneg a,mul_nonneg ha hg]

theorem surplus (p : ℕ) (x e : ℝ) :
    Density.slope p x e^2 - Density.spread p x e - (1+e)*(1+Density.geom x)/2048 =
      (1+e)*(baseline p (Density.geom x)+e^2*saddleLoss p x^2) -
        e*(p:ℝ)^2*(1+Density.geom (x^p)) := by
  rw [saddle_speed,saddle_spread]
  unfold baseline fixedSpread saddleLoss Density.cost Density.mean Density.variance
  ring

theorem width_one (hx : 0 < x) (hu : x < 1) (he : 0 ≤ e) :
    (1+e)*(1+Density.geom x)/2048 ≤ Density.slope 1 x e^2-Density.spread 1 x e := by
  have hg := Density.geom_pos hx hu
  have hh : 1+Density.geom x ≤ baseline 1 (Density.geom x) := by
    unfold baseline
    linarith only [hg]
  rw [← sub_nonneg,surplus,Nat.cast_one,pow_one,one_pow,mul_one]
  have ht := hh.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg e)
    (sq_nonneg (saddleLoss 1 x))))
  exact sub_nonneg.mpr (mul_le_mul (le_add_of_nonneg_left zero_le_one) ht
    (by positivity) (by positivity))

end Packed
end Patterns.Weighted.AxisFlow
