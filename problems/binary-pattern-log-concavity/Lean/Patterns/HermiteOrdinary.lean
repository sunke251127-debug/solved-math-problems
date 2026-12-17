import Patterns.HermiteMixed

/-! Initial even coefficients of the three-step determinant. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

set_option maxHeartbeats 2000000

theorem bulk_low_0 (r : ℕ) :
    (plain (2*r+9)).coeff 0 =
      -((r:ℝ)+4)*(((r:ℝ)+4)+1)*(((r:ℝ)+4)+2) * unitMass (r+6)^2 := by
  rw [plain, show 2*r+9-3=2*r+6 by omega, show 2*r+9+3=2*r+12 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=6)]
  norm_num [falling,Nat.factorial]
  ring

theorem bulk_low_1 (r : ℕ) :
    (plain (2*r+9)).coeff 2 =
      (5*((r:ℝ)+4)+4)*(((r:ℝ)+4)+1)*(((r:ℝ)+4)+2)/2 * unitMass (r+6)^2 := by
  rw [plain, show 2*r+9-3=2*r+6 by omega, show 2*r+9+3=2*r+12 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=6)]
  norm_num [falling,Nat.factorial]
  ring

theorem bulk_low_2 (r : ℕ) :
    (plain (2*r+9)).coeff 4 =
      (3*((r:ℝ)+4)+4)*((r:ℝ)+4)*(((r:ℝ)+4)+1)*(((r:ℝ)+4)+2)/4 * unitMass (r+6)^2 := by
  rw [plain, show 2*r+9-3=2*r+6 by omega, show 2*r+9+3=2*r+12 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=6)]
  norm_num [falling,Nat.factorial]
  ring

theorem bulk_low_3 (r : ℕ) :
    (plain (2*r+9)).coeff 6 =
      (12*((r:ℝ)+4)^2+15*((r:ℝ)+4)-8)*((r:ℝ)+4)*(((r:ℝ)+4)+1)*(((r:ℝ)+4)+2)/120 * unitMass (r+6)^2 := by
  rw [plain, show 2*r+9-3=2*r+6 by omega, show 2*r+9+3=2*r+12 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=6)]
  norm_num [falling,Nat.factorial]
  ring

end Patterns.Hermite
