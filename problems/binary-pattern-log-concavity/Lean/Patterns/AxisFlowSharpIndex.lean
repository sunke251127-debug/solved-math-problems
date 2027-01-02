import Patterns.AxisFlowDebitBound

/-!
# An index shift paid for by the smaller single-step cost

Twice the relative weight loss is at most 13/(3p²).
The odd score comparison therefore rules out every
larger index outside a quadratic window.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem Reserve.square (h : Reserve p n r s) (hm : j ≤ r)
    (hw : 13*(r+2) ≤ 3*(r-j)*p^2) :
    (j:ℝ)+2 ≤ (r+2)*(1-debit p n s (r*p))^2 := by
  have hp : 0 < p := lt_of_lt_of_le (by decide) h.width
  have hh : 13*((r:ℝ)+2) ≤ 3*((r-j:ℕ):ℝ)*p^2 := by exact_mod_cast hw
  rw [Nat.cast_sub hm] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Nat.cast_pos.mpr hp : 0 < (p:ℝ)))
  linarith only [hh,mul_le_mul_of_nonneg_left h.debit_width
    (show 0 ≤ (r:ℝ)+2 by positivity),
    show (0:ℝ) ≤ ((r:ℝ)+2)*debit p n s (r*p)^2*p^2 by positivity]

theorem Reserve.pay (h : Reserve p n r s) (hj : j%2=1) (hr : r%2=1)
    (hm : j ≤ r) (hz : 0 ≤ z) (hw : 13*(r+2) ≤ 3*(r-j)*p^2) :
    oddGap j (z/(p:ℝ)^2) ≤ oddGap r (z/effective p n s (r*p)^2) := by
  have hp : 0 < p := lt_of_lt_of_le (by decide) h.width
  have he := h.allow.pos
  have hu : effective p n s (r*p) ≤ (p:ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ h.debit_nn)
  apply odd_index hj hr hm (by positivity)
  · exact div_le_div_of_nonneg_left hz (by positivity) (pow_le_pow_left₀ he.le hu 2)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    effective,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (h.square hm hw)
    (show 0 ≤ z*(p:ℝ)^2 by positivity)]

theorem Reserve.common {Z : ℝ} (h : Reserve p n r s) (m : Model Z)
    (ho : r%2=1) (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) :
    Common m p n r s (loss r (m.z/effective p n s (r*p)^2)) := by
  have hp : 4 ≤ p := le_trans (by decide) h.width
  have hh := effective_odd m hp ho hl hs h.allow.order h.cost
  have ha : Room p (r+1) n (r+1) 0 := (reserve_long hl).fewer (by omega)
  have hf := tier_pos m (by omega : 1 ≤ p) (ha.fewer (by omega : r-1 ≤ r+1))
    (show s ≤ 2*(r+1) by omega)
  have hg := tier_pos m (by omega : 1 ≤ p) ha (show s ≤ 2*(r+1) by omega)
  exact le_trans (mul_le_of_le_one_left (mul_pos hf hg).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))) hh

end Patterns.Weighted.AxisFlow
