import Patterns.SwitchLaw

/-!
# Contracting the argument of the odd loss

Monotonicity of the denominator controls the change
in the loss by an elementary power difference. This
uses neither a derivative nor a positive lower bound on x.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {u x y : ℝ}

theorem pol_le (i : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : pol x i ≤ pol y i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 => simp [pol]
    | j+2 =>
      simp only [pol]
      exact add_le_add (ih _ (by omega)) (mul_le_mul h (ih _ (by omega))
        (pol_pos hx _).le (hx.trans h))

theorem power_difference (i : ℕ) (ha : 0 ≤ u) (hb : u ≤ 1) :
    1-u^i ≤ (i:ℝ)*(1-u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : u^i ≤ 1 := pow_le_one₀ ha hb
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb)]

theorem loss_contract (i : ℕ) (hx : 0 ≤ x) (ha : 0 ≤ u) (hb : u ≤ 1) :
    u^(2*i)*loss i x ≤ loss i (u^2*x) := by
  have hu : u^2*x ≤ x := mul_le_of_le_one_left hx (pow_le_one₀ ha hb)
  have hv : 0 ≤ u^2*x := by positivity
  have hs := pow_le_pow_left₀ (pol_pos hv i).le (pol_le i hv hu) 2
  rw [loss,loss,mul_pow,← mul_div_assoc,pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (pol_pos hv _)) hs

theorem loss_change (i : ℕ) (hx : 0 ≤ x) (ha : 0 ≤ u) (hb : u ≤ 1) :
    loss i x - loss i (u^2*x) ≤ 2*i*(1-u)*loss i x := by
  have hl : 0 ≤ loss i x := by unfold loss; positivity
  have ht := mul_le_mul_of_nonneg_right (power_difference (2*i) ha hb) hl
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  linarith only [ht,loss_contract i hx ha hb]

end Patterns.Weighted.AxisFlow
