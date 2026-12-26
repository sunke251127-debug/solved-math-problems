import Patterns.BoxCore
import Patterns.ScoreThreeForms

/-!
# Integer binomial coefficients in three variables

Use a common denominator 9! in the three word counts. Clearing
the final comparison then contributes the positive factor (9!)².
-/

noncomputable section
namespace Patterns.Weighted.CoefficientBox.B

def b2 (t : B) := (181440:B)*t*(t-1)
def b3 (t : B) := (60480:B)*t*(t-1)*(t-2)
def b4 (t : B) := (15120:B)*t*(t-1)*(t-2)*(t-3)
def b5 (t : B) := (3024:B)*t*(t-1)*(t-2)*(t-3)*(t-4)
def b6 (t : B) := (504:B)*t*(t-1)*(t-2)*(t-3)*(t-4)*(t-5)
def b7 (t : B) := (72:B)*t*(t-1)*(t-2)*(t-3)*(t-4)*(t-5)*(t-6)
def b8 (t : B) := (9:B)*t*(t-1)*(t-2)*(t-3)*(t-4)*(t-5)*(t-6)*(t-7)
def b9 (t : B) := t*(t-1)*(t-2)*(t-3)*(t-4)*(t-5)*(t-6)*(t-7)*(t-8)

variable (x y z : ℝ) (a : B)

theorem eval_b2 : value x y z (b2 a) = 362880*First.b2 (value x y z a) := by
  norm_num [b2,value_mul,value_sub,First.b2]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b3 : value x y z (b3 a) = 362880*First.b3 (value x y z a) := by
  norm_num [b3,value_mul,value_sub,First.b3]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b4 : value x y z (b4 a) = 362880*First.b4 (value x y z a) := by
  norm_num [b4,value_mul,value_sub,First.b4]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b5 : value x y z (b5 a) = 362880*First.b5 (value x y z a) := by
  norm_num [b5,value_mul,value_sub,First.b5]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b6 : value x y z (b6 a) = 362880*ScoreTwo.b6 (value x y z a) := by
  norm_num [b6,value_mul,value_sub,ScoreTwo.b6,First.b5]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b7 : value x y z (b7 a) = 362880*ScoreTwo.b7 (value x y z a) := by
  norm_num [b7,value_mul,value_sub,ScoreTwo.b7,ScoreTwo.b6,First.b5]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b8 : value x y z (b8 a) = 362880*ScoreThree.b8 (value x y z a) := by
  norm_num [b8,value_mul,value_sub,ScoreThree.b8,
    ScoreTwo.b7,ScoreTwo.b6,First.b5]
  repeat rw [value_num]
  norm_num
  ring

theorem eval_b9 : value x y z (b9 a) = 362880*ScoreThree.b9 (value x y z a) := by
  norm_num [b9,value_mul,value_sub,ScoreThree.b9,ScoreThree.b8,ScoreTwo.b7,ScoreTwo.b6,First.b5]
  repeat rw [value_num]
  norm_num
  ring

end Patterns.Weighted.CoefficientBox.B
