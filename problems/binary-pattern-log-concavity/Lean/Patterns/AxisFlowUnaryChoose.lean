import Patterns.AxisFlowUnaryWalk

/-!
# The price of one more dimer

For fixed total width a dimer removes two singles.
The two ratios are kept integral before casting,
including the case of no additional slack.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_pair (hr : 2*(i+1) ≤ r) :
    ((r-i:ℕ):ℝ)*((i:ℝ)+1)*((r-(i+1)).choose (i+1):ℝ) =
      ((r-2*i:ℕ):ℝ)*((r-2*i-1:ℕ):ℝ)*((r-i).choose i:ℝ) := by
  let u := r-(i+1)
  have h : (u+1)*(i+1)*u.choose (i+1) =
      (u+1-i)*(u-i)*(u+1).choose i := by
    calc
      _ = (u+1)*(u.choose (i+1)*(i+1)) := by ring
      _ = (u.choose i*(u+1))*(u-i) := by rw [Nat.choose_succ_right_eq]; ring
      _ = _ := by rw [Nat.choose_mul_succ_eq]; ring
  have h₁ : u+1 = r-i := by unfold u; omega
  have h₂ : u+1-i = r-2*i := by unfold u; omega
  have h₃ : u-i = r-2*i-1 := by unfold u; omega
  rw [h₂,h₃,h₁] at h
  exact_mod_cast h

theorem unary_slack (s l : ℕ) : ((s+(l+1)).choose (l+1):ℝ) ≤
    ((s:ℝ)+l+1)*((s+l).choose l:ℝ) := by
  have h : (s+l+1).choose (l+1) ≤ (s+l+1)*(s+l).choose l := by
    rw [Nat.add_one_mul_choose_eq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [← Nat.add_assoc]
  exact_mod_cast h

end Patterns.Weighted.AxisFlow
