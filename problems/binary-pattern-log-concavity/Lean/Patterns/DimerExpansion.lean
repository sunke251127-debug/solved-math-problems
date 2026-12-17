import Patterns.DimerOrder

/-! Free factors separated from the polynomial of delays.
Both the moment comparison and the word bridge use this expansion. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def point (p n : ℕ) : ℝ := if n=p then 1 else 0

theorem point_nn (p n : ℕ) : 0 ≤ point p n := by unfold point; split <;> norm_num

theorem point_mul (p : ℕ) (Y : Coeffs) (n : ℕ) :
    (point p ⊛ Y) n=if p ≤ n then Y (n-p) else 0 := by
  simp [convolve,point,ite_mul,show p < n+1 ↔ p ≤ n by omega]

theorem point_shift (p : ℕ) {Y : Coeffs} (hy : Y 0=0) :
    point p ⊛ Y=delay Y p := by
  funext n
  rw [point_mul,delay]
  split
  · rfl
  next h => rw [Nat.sub_eq_zero_of_le (by omega : n ≤ p),hy]

theorem domino_mul (p : ℕ) :
    domino p=point p ⊛ unitPart ⊛ unitPart :=
  (point_shift p (unit_kernel.product unit_kernel).zero).symm

def polynomial {Z : ℝ} (m : Model Z) (p : ℕ) : ℕ → Coeffs
  | 0 => parts unitPart 0
  | 1 => capped p + m.boundary • parts unitPart 0
  | i+2 => capped p ⊛ polynomial m p (i+1)+m.z • (point p ⊛ polynomial m p i)

variable {Z : ℝ} (m : Model Z) (p c : ℕ)

theorem polynomial_nn (i n : ℕ) : 0 ≤ polynomial m p i n := by
  induction i using Nat.strong_induction_on generalizing n with
  | h i ih =>
    match i with
    | 0 => exact free_nn 0 _
    | 1 => exact add_nonneg ((capped_kernel p).nn _) (mul_nonneg m.hb (free_nn 0 _))
    | i+2 =>
      rw [polynomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact add_nonneg (convolve_nn (capped_kernel p).nn (ih (i+1) (by omega)) n)
        (mul_nonneg m.hz (convolve_nn (point_nn p) (ih i (by omega)) n))

theorem expansion (i : ℕ) :
    tiles m p c i=polynomial m p i ⊛ parts unitPart (c+i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [tiles,polynomial,Length.comm,identity_right,Nat.add_zero]
    | 1 =>
      rw [tiles,polynomial,Avoid.edge,Length.add_left,Length.add_left,scale_product,
        scale_product,step,Length.assoc,Length.comm (parts unitPart 0),identity_right]
      rfl
    | i+2 =>
      rw [tiles,polynomial,ih (i+1) (by omega),ih i (by omega),Length.add_left,scale_product,
        step,domino_mul]
      simp only [Length.assoc]
      rw [Length.swap unitPart (polynomial _ _ (i+1)),Length.swap unitPart (polynomial _ _ i),
        Length.swap unitPart (polynomial _ _ i)]
      rfl

theorem extra (i : ℕ) : unitPart ⊛ tiles m p c i=tiles m p (c+1) i := by
  rw [expansion,expansion,Length.swap,show c+1+i=c+i+1 by omega]
  rfl

end Patterns.Weighted.Dimer
