import Patterns.BoxBinomial

/-!
# Integer formulas for the three word rows at score three

Each row has the common factor 9! after evaluation. This keeps the
coefficient check integral even when the variables are real.
-/

noncomputable section
namespace Patterns.Weighted.CoefficientBox.B

variable (x y z : ℝ)

def pair (n x y z : B) := b4 n - 2*b4 x + b4 y + z*b2 x

theorem eval_pair (n i j u : B) :
    value x y z (pair n i j u) =
      362880*ScoreTwo.pair (value x y z n) (value x y z i) (value x y z j)
      (value x y z u) := by
  norm_num [pair,value_add,value_mul,value_sub,ScoreTwo.pair,
    eval_b4,eval_b2]
  repeat rw [value_num]
  norm_num
  ring

def trip (n x y v z : B) :=
  b6 n - 3*b6 x + 3*b6 y - b6 v + 2*z*(b4 x-b4 y)

theorem eval_trip (n i j v u : B) :
    value x y z (trip n i j v u) =
      362880*ScoreTwo.trip (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z u) := by
  norm_num [trip,value_add,value_mul,value_sub,ScoreTwo.trip,
    eval_b6,eval_b4]
  repeat rw [value_num]
  norm_num
  ring

def lineUp (n x : B) := b3 n - b3 x

theorem eval_lineUp (n i : B) :
    value x y z (lineUp n i) =
      362880*ScoreTwo.lineUp (value x y z n) (value x y z i) := by
  norm_num [lineUp,value_sub,ScoreTwo.lineUp,eval_b3]
  ring

def pairUp (n x y z : B) := b5 n - 2*b5 x + b5 y + z*b3 x

theorem eval_pairUp (n i j u : B) :
    value x y z (pairUp n i j u) =
      362880*ScoreTwo.pairUp (value x y z n) (value x y z i) (value x y z j)
      (value x y z u) := by
  norm_num [pairUp,value_add,value_mul,value_sub,ScoreTwo.pairUp,
    eval_b5,eval_b3]
  repeat rw [value_num]
  norm_num
  ring

def tripUp (n x y v z : B) :=
  b7 n - 3*b7 x + 3*b7 y - b7 v + 2*z*(b5 x-b5 y)

theorem eval_tripUp (n i j v u : B) :
    value x y z (tripUp n i j v u) =
      362880*ScoreTwo.tripUp (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z u) := by
  norm_num [tripUp,value_add,value_mul,value_sub,ScoreTwo.tripUp,
    eval_b7,eval_b5]
  repeat rw [value_num]
  norm_num
  ring

def pairDown (n x y v z : B) :=
  b5 n - 3*b5 x + 3*b5 y - b5 v + 2*z*(b3 x-b3 y) + pair n x y z

theorem eval_pairDown (n i j v u : B) :
    value x y z (pairDown n i j v u) =
      362880*ScoreTwo.pairDown (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z u) := by
  norm_num [pairDown,value_add,value_mul,value_sub,ScoreTwo.pairDown,
    eval_b5,eval_b3,eval_pair]
  repeat rw [value_num]
  norm_num
  ring

def tripDown (n x y v w z : B) :=
  b7 n - 4*b7 x + 6*b7 y - 4*b7 v + b7 w +
    3*z*(b5 x-2*b5 y+b5 v)+z*z*b3 y + trip n x y v z

theorem eval_tripDown (n i j v w u : B) :
    value x y z (tripDown n i j v w u) =
      362880*ScoreTwo.tripDown (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z w) (value x y z u) := by
  norm_num [tripDown,value_add,value_mul,value_sub,ScoreTwo.tripDown,
    eval_b7,eval_b5,eval_b3,eval_trip]
  repeat rw [value_num]
  norm_num
  ring

def quart (n x y v w z : B) :=
  b8 n - 4*b8 x + 6*b8 y - 4*b8 v + b8 w +
    3*z*(b6 x-2*b6 y+b6 v)+z*z*b4 y

theorem eval_quart (n i j v w u : B) :
    value x y z (quart n i j v w u) =
      362880*ScoreThree.quart (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z w) (value x y z u) := by
  norm_num [quart,value_add,value_mul,value_sub,ScoreThree.quart,
    eval_b8,eval_b6,eval_b4]
  repeat rw [value_num]
  norm_num
  ring

def quartUp (n x y v w z : B) :=
  b9 n - 4*b9 x + 6*b9 y - 4*b9 v + b9 w +
    3*z*(b7 x-2*b7 y+b7 v)+z*z*b5 y

theorem eval_quartUp (n i j v w u : B) :
    value x y z (quartUp n i j v w u) =
      362880*ScoreThree.quartUp (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z w) (value x y z u) := by
  norm_num [quartUp,value_add,value_mul,value_sub,ScoreThree.quartUp,
    eval_b9,eval_b7,eval_b5]
  repeat rw [value_num]
  norm_num
  ring

def quartDown (n x y v w t z : B) :=
  b9 n - 5*b9 x + 10*b9 y - 10*b9 v + 5*b9 w - b9 t +
    4*z*(b7 x-3*b7 y+3*b7 v-b7 w) + 3*z*z*(b5 y-b5 v) + quart n x y v w z

theorem eval_quartDown (n i j v w t u : B) :
    value x y z (quartDown n i j v w t u) =
      362880*ScoreThree.quartDown (value x y z n) (value x y z i) (value x y z j)
      (value x y z v) (value x y z w) (value x y z t) (value x y z u) := by
  norm_num [quartDown,value_add,value_mul,value_sub,ScoreThree.quartDown,
    eval_b9,eval_b7,eval_b5,eval_quart]
  repeat rw [value_num]
  norm_num
  ring

end Patterns.Weighted.CoefficientBox.B
