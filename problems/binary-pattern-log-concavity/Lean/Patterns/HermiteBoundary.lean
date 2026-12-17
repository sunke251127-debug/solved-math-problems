import Patterns.HermiteMixed

/-! Initial even coefficients of the three-step determinant. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

set_option maxHeartbeats 2000000

theorem edge_low_0 (r : ℕ) :
    (adjusted (2*r+22)).coeff 0 =
      -((r:ℝ)+10)*(((r:ℝ)+10)+1)*(((r:ℝ)+10)+2) * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 0 = _
  simp only [coeff_add,coeff_X_mul_zero]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

theorem edge_low_1 (r : ℕ) :
    (adjusted (2*r+22)).coeff 2 =
      (5*((r:ℝ)+10)^2+33*((r:ℝ)+10)+36)*(((r:ℝ)+10)+2)/2 * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 2 = _
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega,
    show 2*r+22-3=2*r+19 by omega, show 2*r+22+3=2*r+25 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

theorem edge_low_2 (r : ℕ) :
    (adjusted (2*r+22)).coeff 4 =
      (3*((r:ℝ)+10)^2+28*((r:ℝ)+10)+48)*(((r:ℝ)+10)+1)*(((r:ℝ)+10)+2)/4 * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 4 = _
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega,
    show 2*r+22-3=2*r+19 by omega, show 2*r+22+3=2*r+25 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

theorem edge_low_3 (r : ℕ) :
    (adjusted (2*r+22)).coeff 6 =
      (12*((r:ℝ)+10)^3+159*((r:ℝ)+10)^2+496*((r:ℝ)+10)+240)*(((r:ℝ)+10)+1)*(((r:ℝ)+10)+2)/120 * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 6 = _
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega,
    show 2*r+22-3=2*r+19 by omega, show 2*r+22+3=2*r+25 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

theorem edge_low_4 (r : ℕ) :
    (adjusted (2*r+22)).coeff 8 =
      (24*((r:ℝ)+10)^3+399*((r:ℝ)+10)^2+1633*((r:ℝ)+10)+1128)*((r:ℝ)+10)*(((r:ℝ)+10)+1)*(((r:ℝ)+10)+2)/3360 * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 8 = _
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega,
    show 2*r+22-3=2*r+19 by omega, show 2*r+22+3=2*r+25 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

theorem edge_low_5 (r : ℕ) :
    (adjusted (2*r+22)).coeff 10 =
      (96*((r:ℝ)+10)^4+1872*((r:ℝ)+10)^3+8809*((r:ℝ)+10)^2+4523*((r:ℝ)+10)-4140)*((r:ℝ)+10)*(((r:ℝ)+10)+1)*(((r:ℝ)+10)+2)/302400 * unitMass (r+12)^2 := by
  rw [adjusted_eq, show 2*r+22=2*r+18+4 by omega, previous_eq]
  change (plain (2*r+21) + X * (C 2 * derivative (plain (2*r+22)) +
    X * (C 4 * plain (2*r+22)))).coeff 10 = _
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  unfold plain
  rw [show 2*r+21-3=2*r+18 by omega, show 2*r+21+3=2*r+24 by omega,
    show 2*r+22-3=2*r+19 by omega, show 2*r+22+3=2*r+25 by omega]
  simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
  simp (disch := decide) only [low_coeff (q:=12)]
  norm_num [falling,Nat.factorial]
  ring

end Patterns.Hermite
