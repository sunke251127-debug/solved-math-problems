import Patterns.AxisBandResponse
import Patterns.AxisWords

/-!
# A strictly increasing logarithmic drop for the odd branch

The activity z has not been rescaled in the derivative.
The bounds compare the slope with the loss in value from
zero activity and hold independently of the other branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Low Switch

variable {P K j : ℕ} {z w : ℝ}

def oddBranch (P j : ℕ) (z : ℝ) := oddGap j (z/(P:ℝ)^2)

def drop (P j : ℕ) (z : ℝ) :=
  scale 1 j * ((j:ℝ)+1) * response (j/2) (z/(P:ℝ)^2)

theorem drop_pos (hp : 1 ≤ P) (hz : 0 < z) (j : ℕ) :
    0 < drop P j z :=
  mul_pos (show 0 < scale 1 j*((j:ℝ)+1) by unfold scale; positivity)
    (response_pos (by positivity) _)

theorem drop_strict (hp : 1 ≤ P) (hz : 0 < z) (h : z < w) (j : ℕ) :
    drop P j z < drop P j w :=
  mul_lt_mul_of_pos_left
    (response_strict (by positivity) (div_lt_div_of_pos_right h (by positivity)) _)
    (by unfold scale; positivity)

theorem drop_bounds (hp : 1 ≤ P) (hz : 0 < z) (ho : j%2 = 1) :
    scale 1 j - oddBranch P j z ≤ drop P j z ∧
      drop P j z ≤ j * (scale 1 j - oddBranch P j z) := by
  have hj : 2*(j/2)+1 = j := by omega
  have he : 2*↑(j/2:ℕ)+(1:ℝ) = j := by exact_mod_cast hj
  have hs := response_bounds (show 0 < z/(P:ℝ)^2 by positivity) (j/2)
  rw [hj,he] at hs
  have hc : 0 < scale 1 j*((j:ℝ)+1) := by unfold scale; positivity
  unfold drop oddBranch oddGap
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs.1 hc.le]
  · linarith only [mul_le_mul_of_nonneg_left hs.2 hc.le]

theorem branch_deriv (hp : 1 ≤ P) (hz : 0 < z) (ho : j%2 = 1) :
    HasDerivAt (oddBranch P j) (-drop P j z / z) z := by
  have ht : 0 < z/(P:ℝ)^2 := by positivity
  have hd := loss_deriv ht (j/2)
  rw [show 2*(j/2)+1 = j by omega] at hd
  have hg := hd.comp z ((hasDerivAt_id' z).div_const ((P:ℝ)^2))
  have h := (((hg.const_mul ((j:ℝ)+1)).const_sub (1:ℝ)).const_mul (scale 1 j))
  rw [show -drop P j z / z =
      scale 1 j * (-(((j:ℝ)+1) * (response (j/2) (z/(P:ℝ)^2) /
        (z/(P:ℝ)^2) * (1/(P:ℝ)^2)))) by
    unfold drop
    field_simp
    <;> ring]
  exact h

end Patterns.Weighted.AxisBand
