import Patterns.AxisFlowDoubleInitial

/-!
# Factorial moments at width two

Multiplying the coefficient at excess j by j! puts
the binomial estimates between ordinary powers.
At zero excess the two estimates coincide.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

def doubleMass (s r j : ℕ) (z : ℝ) :=
  (j.factorial:ℝ)*main 2 (s+r+j) s r 0 z

theorem double_at (hs : n=s+r+j+a) (z : ℝ) :
    (j.factorial:ℝ)*main 2 n s r a z = doubleMass s r j z := by
  rw [hs, doubleMass]
  exact congrArg (fun b : ℝ => (j.factorial:ℝ)*b)
    (by simpa only [Nat.zero_add] using move 2 (s+r+j) s r 0 a z)

theorem double_bounds (hz : 0 ≤ z) (s r j : ℕ) :
    pol z r*(s:ℝ)^j ≤ doubleMass s r j z ∧
    doubleMass s r j z ≤ pol z r*((s:ℝ)+r+j)^j := by
  obtain ⟨hl,hu⟩ := double_raw hz (s+r+j) s r 0
  rw [shifted_complement (show s+r+j=0+r+s+j by omega)] at hl
  rw [shifted_complement (show s+r+j=0+(s+r)+j by omega)] at hu
  have ha : s^j ≤ j.factorial*(s+j).choose j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega : s ≤ s+j+1-j) j).trans
      (Nat.pow_sub_le_descFactorial (s+j) j)
  have hb : j.factorial*(s+r+j).choose j ≤ (s+r+j)^j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hp := (pol_pos hz r).le
  have hj : 0 ≤ (j.factorial:ℝ) := by positivity
  unfold doubleMass
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl hj)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp
    exact_mod_cast ha
  apply (mul_le_mul_of_nonneg_left hu hj).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp
  exact_mod_cast hb

theorem double_zero (hz : 0 ≤ z) (s r : ℕ) : doubleMass s r 0 z = pol z r := by
  obtain ⟨hl,hu⟩ := double_bounds hz s r 0
  rw [pow_zero,mul_one] at hl hu
  exact le_antisymm hu hl

end Patterns.Weighted.AxisFlow
