import Patterns.AxisFlowDebitBound
import Patterns.AxisFlowTangent

/-!
# Paying the quadratic term in the tangent estimate

The reduction in the endpoint charge is quadratic
in the inverse length. After paying for the square
of the monomer error it still saves 3ps/(2n).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem Reserve.small_debit (h : Reserve p n r s) :
    debit p n s (r*p)*p ≤ 1/12 := by
  have hp : (55:ℝ) ≤ p := by exact_mod_cast h.width
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ) by linarith)
  linarith only [hp,h.debit_width]

theorem Reserve.debit_lt (h : Reserve p n r s) : debit p n s (r*p) < 1 := by
  have hp : (55:ℝ) ≤ p := by exact_mod_cast h.width
  linarith only [h.small_debit,mul_le_mul_of_nonneg_left hp h.debit_nn]

theorem Reserve.small_shift (h : Reserve p n r s) (hy : y ≤ 8/5*p) :
    debit p n s (r*p)*y ≤ 1/6 := by
  linarith only [h.small_debit,mul_le_mul_of_nonneg_left hy h.debit_nn]

theorem Reserve.step_price (h : Reserve p n r s) (hy : y ≤ 8/5*p) :
    (2*debit p n s (r*p)+4*y*debit p n s (r*p)^2)*(n:ℝ)^2 ≤
      (s:ℝ)*(n-3/2*p*s) := by
  have hp : (55:ℝ) ≤ p := by exact_mod_cast h.width
  have hn := h.positive
  have hu : 2*debit p n s (r*p)*n ≤ (s:ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
    linarith only [h.debit_ineq,show (0:ℝ) ≤ (p:ℝ)^2*s^2 by positivity]
  have hh := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (by norm_num) h.debit_nn) (Nat.cast_nonneg _)) hu 2
  linarith only [h.debit_ineq,mul_le_mul_of_nonneg_right hy
    (show 0 ≤ debit p n s (r*p)^2*(n:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ (p:ℝ)*s^2 by positivity),
    show 0 ≤ (p:ℝ)*s^2 by positivity]

theorem Reserve.remains (h : Reserve p n r s) :
    0 ≤ (n:ℝ)-3/2*p*s := by
  have ht : (p:ℝ)^2*s ≤ 13*n := by exact_mod_cast h.length
  have hp : (55:ℝ) ≤ p := by exact_mod_cast h.width
  linarith only [ht,mul_le_mul_of_nonneg_right hp (show 0 ≤ (p:ℝ)*s by positivity),
    Nat.cast_nonneg (α:=ℝ) n]

end Patterns.Weighted.AxisFlow
