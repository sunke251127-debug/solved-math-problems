import Patterns.AxisFlowLengthReserve

/-!
# Two bounds on the remaining single-step cost

After the midpoint comparison the new loss has
a negative quadratic term in the inverse length.
Optimizing the quadratic gives a bound using only p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem Reserve.credit_floor (h : Reserve p n r s) :
    (p:ℝ)^2*s ≤ 13*n*credit p n s := by
  have hh : 12*(p:ℝ)^2*s ≤ 13*((s-1:ℕ):ℝ)*((p-1:ℕ):ℝ)*((p-3:ℕ):ℝ) := by
    rw [mul_assoc (13:ℝ),mul_assoc (13:ℝ)]
    exact_mod_cast reserve_credit h.width h.order
  have hp := h.width
  have hs := h.order
  have hn := h.positive
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (by omega : 3 ≤ p)] at hh
  push_cast at hh
  rw [credit,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]

theorem Reserve.debit_nn (h : Reserve p n r s) : 0 ≤ debit p n s (r*p) := by
  have ht : ((r*p:ℕ):ℝ)+s < n := by exact_mod_cast h.allow.room
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.allow.credit_le) (Nat.cast_nonneg _))
    (by linarith only [ht])

theorem Reserve.debit_ineq (h : Reserve p n r s) :
    2*debit p n s (r*p)*n*n ≤ (s:ℝ)*(n-3/52*p^2*s) := by
  have ht : ((r*p:ℕ):ℝ)+s < n := by exact_mod_cast h.allow.room
  have hl : 52*(((r*p:ℕ):ℝ)+s) ≤ (p:ℝ)^2*s := by exact_mod_cast h.cover
  have hc : (1-credit p n s)*n ≤
      ((n:ℝ)-((r*p:ℕ):ℝ)-s)*(1-3/52*((p:ℝ)^2*s)/n) := by
    have hn := h.positive
    rw [mul_sub,mul_one,← mul_div_assoc,le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right h.credit_floor (Nat.cast_nonneg (α:=ℝ) n),
      show (0:ℝ) ≤ (((r*p:ℕ):ℝ)+s)*((p:ℝ)^2*s) by positivity]
  have hn := h.positive
  have he : (1-credit p n s)*n*n ≤
      ((n:ℝ)-((r*p:ℕ):ℝ)-s)*(n-3/52*p^2*s) := by
    have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n)
    rw [mul_assoc ((n:ℝ)-((r*p:ℕ):ℝ)-s),sub_mul (1:ℝ) (3/52*((p:ℝ)^2*s)/n),one_mul,
      div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hh
    simpa only [mul_assoc] using hh
  rw [debit,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by linarith only [ht])]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) s)]

theorem Reserve.debit_width (h : Reserve p n r s) :
    2*debit p n s (r*p)*p^2 ≤ 13/3 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.positive
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  linarith only [mul_le_mul_of_nonneg_right h.debit_ineq (sq_nonneg (p:ℝ)),
    sq_nonneg (26*(n:ℝ)-3*p^2*s)]

end Patterns.Weighted.AxisFlow
