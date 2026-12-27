import Patterns.DimerSignPlain
import Patterns.DimerSignModel
import Patterns.ExcessWords

/-!
# From the original count to the two summands

The boundary bit is the same parameter in all three rows.
When the unmodified tiling length is zero, the boundary summand
has negative length and is identically zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset Axis Joint

variable {c : Center} {r t : ℕ} {z : ℝ}

theorem eval_block (t : ℕ) (N : ℤ) (s : ℕ) (r : ℤ) (e z : ℝ) :
    evaluate t (block N s r e) z =
    evaluate t (coef N s r) z + e * evaluate t (coef N s (r-1)) z := by
  unfold evaluate
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [block,add_mul,mul_assoc]

theorem eval_empty (t : ℕ) (N : ℤ) (s : ℕ) (z : ℝ) :
    evaluate t (coef N s (-1)) z = 0 := by
  apply sum_eq_zero
  intro i _
  rw [coef_out _ _ (by omega : (i:ℤ) < 0 ∨ (-1:ℤ) < 2*(i:ℤ)),zero_mul]

theorem model_eval {Z : ℝ} (w : Model Z) (s n a : ℕ) (ht : r ≤ t+1) :
    row w 1 s n r a = evaluate t (block ((n:ℤ)-a) s r w.boundary) w.z := by
  rw [eval_block,← original_plain w.z s n a ht]
  cases r with
  | zero =>
    rw [Nat.cast_zero,zero_sub,eval_empty,mul_zero,add_zero,Excess.plain_zero,row]
  | succ r =>
    rw [Nat.cast_succ,add_sub_cancel_right,← original_plain w.z s n a (by omega : r ≤ t+1)]
    exact Excess.expand w s n r a

theorem literal_row (hp : c.p=1) (hz : 0 ≤ z) {k : ℕ} (ht : Excess.R c k ≤ t+1) :
    c.row z k = evaluate t
      (block ((c.n:ℤ)-offset c) (Excess.S c k) (Excess.R c k) (offset c)) z := by
  rw [Excess.row_eq hp hz,model_eval _ _ _ _ ht,Excess.boundary_eq]
  have he : (if Excess.edge c then (1:ℝ) else 0) = (offset c:ℝ) := by
    rw [← Excess.bit]
    split <;> norm_num
  rw [he]
  rfl

end Patterns.Weighted.DimerSign
