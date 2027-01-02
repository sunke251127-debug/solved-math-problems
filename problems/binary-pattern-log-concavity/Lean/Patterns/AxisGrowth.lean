import Patterns.AxisCurve

/-!
# The growing terms in the discrete curvature calculation

D and C are obtained from v by rational operations. The first-order
system for the pair gives the second differences without expanding
large powers or extending the score to a real parameter.
-/

noncomputable section
namespace Patterns.Weighted.Axis.Curve
open Set

def D (y : ℝ) (n : ℕ) := (1-y)*v y n/(y-v y n^2)
def C (y : ℝ) (n : ℕ) := v y n * D y n
def H (P : ℕ) (y : ℝ) (n : ℕ) := C y n + ((P:ℝ)+1)*(D y n + v y n)

variable {y : ℝ}

theorem D_nn (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 ≤ D y n :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hy.2.le) (v_nonneg hy n))
    (sub_nonneg.mpr (v_sq hy n).le)

theorem C_nn (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 ≤ C y n :=
  mul_nonneg (v_nonneg hy n) (D_nn hy n)

theorem D_step (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    D y (n+1) = D y n + 1 + 2*(y*D y n+C y n)/(1-y) := by
  have hn := v_nonneg hy n
  have h := sub_pos.mpr hy.2
  have h₀ := sub_pos.mpr (v_sq hy n)
  have h₁ := sub_pos.mpr (v_sq hy (n+1))
  unfold C D
  field_simp
  rw [v_step]
  field_simp
  ring

theorem C_step (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    C y (n+1) = C y n + y + 2*y*(D y n+C y n)/(1-y) := by
  have hn := v_nonneg hy n
  have h := sub_pos.mpr hy.2
  have h₀ := sub_pos.mpr (v_sq hy n)
  unfold C
  rw [D_step hy,v_step]
  unfold C D
  field_simp
  ring

theorem D_inc (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : D y n + 1 ≤ D y (n+1) := by
  rw [D_step hy]
  have := D_nn hy n
  have := C_nn hy n
  have := hy.1
  have := sub_pos.mpr hy.2
  exact le_add_of_nonneg_right (by positivity)

theorem C_inc (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : C y n ≤ C y (n+1) := by
  rw [C_step hy]
  have := D_nn hy n
  have := C_nn hy n
  have := hy.1
  have := sub_pos.mpr hy.2
  exact (le_add_of_nonneg_right hy.1.le).trans (le_add_of_nonneg_right (by positivity))

theorem D_dd (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    dd (D y) n = 4*y/(1-y) * D y (n+1) := by
  have := sub_pos.mpr hy.2
  unfold dd
  rw [D_step hy (n+1),D_step hy n,C_step hy n]
  field_simp
  ring

theorem C_dd (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    dd (C y) n = 2*y + 4*y/(1-y) * C y (n+1) := by
  have := sub_pos.mpr hy.2
  unfold dd
  rw [C_step hy (n+1),C_step hy n,D_step hy n]
  field_simp
  ring

theorem H_zero (P : ℕ) (y : ℝ) : H P y 0 = 0 := by simp [H,C,D,v]

/-- The third forward difference controls the curvature after dividing by m. -/
theorem H_ddd {P : ℕ} (hp : 1 ≤ P) (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    8*y+4*y^2 ≤ dd (H P y) (n+1) - dd (H P y) n := by
  have hd := sub_pos.mpr hy.2
  have ht : 4*y + 4*y^2 ≤ 4*y/(1-y) := by
    rw [le_div_iff₀ hd]
    linarith only [pow_pos hy.1 3]
  have hpos : 0 < 4*y/(1-y) := by have := hy.1; positivity
  have hm : 4*y+2*y^2 ≤ dd (D y) (n+1) - dd (D y) n +
      (dd (v y) (n+1) - dd (v y) n) := by
    rw [D_dd hy,D_dd hy]
    linarith only [ht, v_ddd hy n,mul_le_mul_of_nonneg_left (D_inc hy (n+1)) hpos.le]
  have hc : dd (C y) n ≤ dd (C y) (n+1) := by
    rw [C_dd hy,C_dd hy]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (C_inc hy _) hpos.le)
  have hh := mul_le_mul (show (2:ℝ) ≤ P+1 by exact_mod_cast (show 2 ≤ P+1 by omega))
    hm (by have := hy.1; positivity) (by positivity)
  unfold dd at hh hc ⊢
  unfold H
  linarith only [hh,hc]

end Patterns.Weighted.Axis.Curve
