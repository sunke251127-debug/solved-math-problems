import Patterns.BoxRows

/-!
# From a Boolean coefficient test to the actual score-three inequality

For each orientation we evaluate the three integer rows, cancel the
positive common square and keep the parameter of the reference explicit.
-/

noncomputable section
namespace Patterns.Weighted.CoefficientBox.B

def difference (p z a b c : B) :=
  (4*(b*b)-5*a*c)*(p*p*p+2*p*z)*(p*p*p+2*p*z)+4*z*z*z*(b*b)

variable {x y z : ℝ}

theorem eval_difference (p a b c : B) {u v w : ℝ}
    (ha : value x y z a = 362880*u) (hb : value x y z b = 362880*v)
    (hc : value x y z c = 362880*w) :
    value x y z (difference p Z a b c) =
      362880^2 * ScoreThree.difference (value x y z p) z u v w := by
  norm_num [difference,ScoreThree.difference,value_add,value_sub,value_mul,
    value_Z,ha,hb,hc]
  repeat rw [value_num]
  norm_num
  ring

def dirI (p n x y v w t z : B) :=
  difference p z (pairDown n x y v z) (tripDown n x y v w z) (quartDown n x y v w t z)

theorem eval_dirI (p n i j v w t : B) :
    value x y z (dirI p n i j v w t Z) =
      362880^2 * ScoreThree.dirI (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) (value x y z t) z := by
  unfold dirI ScoreThree.dirI
  apply eval_difference
  · rw [eval_pairDown,value_Z]
  · rw [eval_tripDown,value_Z]
  · rw [eval_quartDown,value_Z]

theorem check_I (p n i j v w t : B) (hc : check (dirI p n i j v w t Z) = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < ScoreThree.dirI (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) (value x y z t) z := by
  have h := sound x y z _ hc hx hy hz
  rw [eval_dirI] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

def dirII (p n x y v w z : B) :=
  difference p z (pair n x y z + lineUp n x) (trip n x y v z + pairUp n x y z)
    (quart n x y v w z + tripUp n x y v z)

theorem eval_dirII (p n i j v w : B) :
    value x y z (dirII p n i j v w Z) =
      362880^2 * ScoreThree.dirII (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  unfold dirII ScoreThree.dirII
  apply eval_difference
  · rw [value_add,eval_pair,eval_lineUp,value_Z,mul_add]
  · rw [value_add,eval_trip,eval_pairUp,value_Z,mul_add]
  · rw [value_add,eval_quart,eval_tripUp,value_Z,mul_add]

theorem check_II (p n i j v w : B) (hc : check (dirII p n i j v w Z) = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < ScoreThree.dirII (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  have h := sound x y z _ hc hx hy hz
  rw [eval_dirII] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

def dirIII (p n x y v w z : B) :=
  difference p z (pair n x y z) (trip n x y v z) (quart n x y v w z)

theorem eval_dirIII (p n i j v w : B) :
    value x y z (dirIII p n i j v w Z) =
      362880^2 * ScoreThree.dirIII (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  unfold dirIII ScoreThree.dirIII
  apply eval_difference
  · rw [eval_pair,value_Z]
  · rw [eval_trip,value_Z]
  · rw [eval_quart,value_Z]

theorem check_III (p n i j v w : B) (hc : check (dirIII p n i j v w Z) = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < ScoreThree.dirIII (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  have h := sound x y z _ hc hx hy hz
  rw [eval_dirIII] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

def dirIV (p n x y v w z : B) :=
  difference p z (pairUp n x y z) (tripUp n x y v z) (quartUp n x y v w z)

theorem eval_dirIV (p n i j v w : B) :
    value x y z (dirIV p n i j v w Z) =
      362880^2 * ScoreThree.dirIV (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  unfold dirIV ScoreThree.dirIV
  apply eval_difference
  · rw [eval_pairUp,value_Z]
  · rw [eval_tripUp,value_Z]
  · rw [eval_quartUp,value_Z]

theorem check_IV (p n i j v w : B) (hc : check (dirIV p n i j v w Z) = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < ScoreThree.dirIV (value x y z p) (value x y z n) (value x y z i)
        (value x y z j) (value x y z v) (value x y z w) z := by
  have h := sound x y z _ hc hx hy hz
  rw [eval_dirIV] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

end Patterns.Weighted.CoefficientBox.B
