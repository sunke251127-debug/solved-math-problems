import Patterns.ScoreTwoForms

/-!
# The score-three comparison in four orientations

The first argument is the parameter used for the reference O₃.
It may differ from the shift size p used for the counts.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open First ScoreTwo

def b8 (t : ℝ) := b7 t * (t-7)/8
def b9 (t : ℝ) := b8 t * (t-8)/9

def difference (p z a b c : ℝ) :=
  (4*b^2-5*a*c)*(p^3+2*p*z)^2+4*z^3*b^2

def quart (n x y v w z : ℝ) :=
  b8 n - 4*b8 x + 6*b8 y - 4*b8 v + b8 w +
    3*z*(b6 x-2*b6 y+b6 v)+z^2*b4 y

def quartUp (n x y v w z : ℝ) :=
  b9 n - 4*b9 x + 6*b9 y - 4*b9 v + b9 w +
    3*z*(b7 x-2*b7 y+b7 v)+z^2*b5 y

def quartDown (n x y v w t z : ℝ) :=
  b9 n - 5*b9 x + 10*b9 y - 10*b9 v + 5*b9 w - b9 t +
    4*z*(b7 x-3*b7 y+3*b7 v-b7 w) + 3*z^2*(b5 y-b5 v) + quart n x y v w z

def dirI (p n x y v w t z : ℝ) :=
  difference p z (pairDown n x y v z) (tripDown n x y v w z) (quartDown n x y v w t z)

def dirII (p n x y v w z : ℝ) :=
  difference p z (pair n x y z + lineUp n x) (trip n x y v z + pairUp n x y z)
    (quart n x y v w z + tripUp n x y v z)

def dirIII (p n x y v w z : ℝ) :=
  difference p z (pair n x y z) (trip n x y v z) (quart n x y v w z)

def dirIV (p n x y v w z : ℝ) :=
  difference p z (pairUp n x y z) (tripUp n x y v z) (quartUp n x y v w z)

theorem s8 (n a : ℕ) : shifted n 8 a = b8 (n-a:ℕ) := by
  have h := shifted_succ n a 7
  rw [s7] at h
  unfold b8
  norm_num at h
  linarith only [h]

theorem s9 (n a : ℕ) : shifted n 9 a = b9 (n-a:ℕ) := by
  have h := shifted_succ n a 8
  rw [s8] at h
  unfold b9
  norm_num at h
  linarith only [h]

end Patterns.Weighted.ScoreThree
