import Patterns.SingleScoreStrict

/-!
# Score two and the two comparison polynomials

Use Q₂ for directions II, III and IV. In direction I the linear
term of the left neighbor can be large, so use O₃ instead.
Arguments n, x, y, v, w denote the length after the offset and its
first four truncated shifts by p.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

def b6 (t : ℝ) := b5 t * (t-5)/6
def b7 (t : ℝ) := b6 t * (t-6)/7

def constant (a b c : ℝ) := 3*b^2-4*a*c

def adjusted (p z a b c : ℝ) :=
  (11*b^2-15*a*c)*(p^3+2*p*z)^2+16*z^3*b^2

def line (n x : ℝ) := b2 n - b2 x

def pair (n x y z : ℝ) := b4 n - 2*b4 x + b4 y + z*b2 x

def trip (n x y v z : ℝ) :=
  b6 n - 3*b6 x + 3*b6 y - b6 v + 2*z*(b4 x-b4 y)

def lineUp (n x : ℝ) := b3 n - b3 x

def pairUp (n x y z : ℝ) := b5 n - 2*b5 x + b5 y + z*b3 x

def tripUp (n x y v z : ℝ) :=
  b7 n - 3*b7 x + 3*b7 y - b7 v + 2*z*(b5 x-b5 y)

def lineDown (n x y z : ℝ) := b3 n - 2*b3 x + b3 y + z*x + line n x

def pairDown (n x y v z : ℝ) :=
  b5 n - 3*b5 x + 3*b5 y - b5 v + 2*z*(b3 x-b3 y) + pair n x y z

def tripDown (n x y v w z : ℝ) :=
  b7 n - 4*b7 x + 6*b7 y - 4*b7 v + b7 w +
    3*z*(b5 x-2*b5 y+b5 v)+z^2*b3 y + trip n x y v z

def dirI (p n x y v w z : ℝ) :=
  adjusted p z (lineDown n x y z) (pairDown n x y v z) (tripDown n x y v w z)

def dirII (n x y v z : ℝ) :=
  constant (line n x + n) (pair n x y z + lineUp n x)
    (trip n x y v z + pairUp n x y z)

def dirIII (n x y v z : ℝ) :=
  constant (line n x) (pair n x y z) (trip n x y v z)

def dirIV (n x y v z : ℝ) :=
  constant (lineUp n x) (pairUp n x y z) (tripUp n x y v z)

theorem shifted_succ (n a s : ℕ) :
    shifted n (s+1) a * ((s:ℝ)+1) = shifted n s a * (↑(n-a:ℕ)-(s:ℝ)) := by
  unfold shifted
  split
  · by_cases hl : s ≤ n-a
    · have h := congrArg ((↑) : ℕ → ℝ) (Nat.choose_succ_right_eq (n-a) s)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_add,Nat.cast_one] at h
      exact h
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.choose_eq_zero_of_lt (by omega)]
    simp
  simp

theorem s6 (n a : ℕ) : shifted n 6 a = b6 (n-a:ℕ) := by
  have h := shifted_succ n a 5
  rw [s5] at h
  unfold b6
  norm_num at h
  linarith only [h]

theorem s7 (n a : ℕ) : shifted n 7 a = b7 (n-a:ℕ) := by
  have h := shifted_succ n a 6
  rw [s6] at h
  unfold b7
  norm_num at h
  linarith only [h]

end Patterns.Weighted.ScoreTwo
