import Patterns.BulkMass
import Patterns.BulkSquare
import Patterns.BulkAnchor

/-! Combining the two supports gives a uniform lower bound with
finite-p corrections. The cubic can be absorbed by a positive square. -/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def correction (s : ℝ) := 70*s + 800*s^2

private lemma absorb {s : ℝ} (hs : 0 < s) :
    correction s ≤ 28.3*s - 82*s^2 + penalty s := by
  have ht : 0 < 2.8 - 242*s + 6700*s^2 := by
    linarith only [sq_nonneg (6700*s - 121)]
  unfold correction penalty
  linarith only [mul_pos hs ht]

variable {y a s d : ℝ}

theorem Reserve.exponent (hb : Reserve y a s d) (hd : 0 ≤ d) (hy : 1 ≤ y) (ha : 0 < a) (hs : 0 < s)
    (hs' : s ≤ 1/14) :
    12.001 + (correction s + 5.89*d) ≤ shift y a + (y - 1/450 + penalty s) := by
  have ht : 4 + 0.73998*y + 0.17667*a - 0.68/a ≤ shift y a + y := by
    unfold shift
    rw [show (11.32:ℝ) = 283/25 by norm_num]
    linarith only [hy,ha]
  linarith only [hb.cost hd hy ha hs hs',absorb hs,ht]

theorem Reserve.estimate (hb : Reserve y a s d) (hd : 0 ≤ d) (hy : 1 ≤ y) (ha : 0 < a) (hay : a < y)
    (hs : 0 < s) (hs' : s ≤ 1/14) {v : ℝ} (hv : y - 1/450 + penalty s ≤ v) :
    72 * exp (correction s + 5.89*d) < factor y a * exp v := by
  calc
    _ < anchor * exp 12.001 * exp (correction s + 5.89*d) := mul_lt_mul_of_pos_right at_anchor (exp_pos _)
    _ = anchor * exp (12.001 + (correction s + 5.89*d)) := by rw [exp_add 12.001 _,mul_assoc]
    _ ≤ anchor * exp (shift y a + v) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((hb.exponent hd hy ha hs hs').trans (add_le_add le_rfl hv)))
      (by unfold anchor; positivity)
    _ ≤ _ := by
      rw [exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (support ha hay) (exp_pos _).le

end Patterns.Density.Barrier
