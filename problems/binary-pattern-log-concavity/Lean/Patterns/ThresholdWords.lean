import Patterns.WeightedFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The three adjacent literal counts for the descending three-letter extras.
Here x is the excess of the word length over six. -/

noncomputable section
namespace Patterns.Weighted.Threshold

variable {Z : ℝ} (w : Family Z)

private theorem choose_step (n k : ℕ) :
    (n.choose (k+1) : ℝ) = n.choose k * ((n : ℝ)-k) / (k+1 : ℝ) := by
  rcases lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt h]
    simp
  apply (eq_div_iff (by positivity : (k+1 : ℝ) ≠ 0)).2
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using a

private theorem choose3 (n : ℕ) :
    (n.choose 3 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)/6 := by
  rw [choose_step n 2, choose_step n 1, choose_step n 0, Nat.choose_zero_right]
  push_cast
  ring

private theorem choose4 (n : ℕ) :
    (n.choose 4 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)/24 := by
  rw [choose_step n 3, choose3]
  push_cast
  ring

private theorem choose5 (n : ℕ) :
    (n.choose 5 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)*(n-4 : ℝ)/120 := by
  rw [choose_step n 4, choose4]
  push_cast
  ring

private theorem down (hb : w.base = true) (hu : w.start = true) (hp : w.a + w.b = 1)
    (n k : ℕ) (hn : 1 ≤ n) : w.words n k = row w.model 1 (k+1) n k 0 := by
  rw [w.words_eq_entry n k hn, entry, hp]
  simp [Family.model, Family.offset, hb, hu]

/-- The factors in the three nontrivial binomial sums. -/
def left (x z : ℝ) := (x+5)*z+x+2
def center (x z : ℝ) := (2*z+1)*x+8*z
def right (x z : ℝ) := (x+3)*(x+4)*z^2+3*(x-1)*(x+3)*z+(x-1)*(x-2)

theorem three_entries (hb : w.base = true) (hu : w.start = true) (hp : w.a + w.b = 1)
    (x : ℕ) :
    w.words (x+6) 2 = (x+3 : ℝ)*(x+4)*left x w.z/6 ∧
    w.words (x+6) 3 = (x+1 : ℝ)*(x+2)*(x+3)*center x w.z/24 ∧
    w.words (x+6) 4 = (x : ℝ)*(x+1)*(x+2)*right x w.z/120 := by
  have hz : w.model.z = w.z := rfl
  have he : w.model.boundary = 0 := by simp [Family.model, hb, hu]
  simp only [down w hb hu hp (x+6) _ (by omega : 1 ≤ x+6), row, Finset.sum_range_one,
    hz, he, zero_mul, add_zero, shifted, left, center, right]
  simp (disch := omega) only [if_pos, Nat.add_sub_assoc]
  norm_num
  simp only [choose3, choose4, choose5]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

def numerator (x z : ℝ) := x*(x+4)*left x z*right x z
def denom (x z : ℝ) := (x+1)*(x+2)*(x+3)*center x z ^ 2

def value (x z : ℝ) := 4*(1-4*numerator x z/(5*denom x z))

def step (x z : ℝ) :=
    (x+4)*center (x+1) z ^ 2 * numerator x z -
    (x+1)*center x z ^ 2 * numerator (x+1) z

private theorem center_pos {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    0 < center x z := by unfold center; positivity

theorem third_gap (hb : w.base = true) (hu : w.start = true) (hp : w.a + w.b = 1)
    (hz : 0 < w.z) (x : ℕ) :
    0 < w.words (x+6) 3 ∧ w.gap false (x+6) 3 = value x w.z := by
  obtain ⟨a,b,c⟩ := three_entries w hb hu hp x
  have t := center_pos (Nat.cast_nonneg (α := ℝ) x) hz
  constructor
  · rw [b]; positivity
  · unfold Family.gap
    norm_num only [show 3-1=2 by rfl, show 3+1=4 by rfl, a,b,c,
      Bool.false_eq_true, if_false, Nat.cast_ofNat]
    unfold value denom numerator
    field_simp
    ring

theorem difference {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    value (x+1) z - value x z =
    16*step x z / (5*(x+1)*(x+2)*(x+3)*(x+4)*center x z^2*center (x+1) z^2) := by
  have h := center_pos hx hz
  have h' := center_pos (show 0 ≤ x+1 by positivity) hz
  unfold value denom step
  rw [show x+1+1=x+2 by ring,show x+1+2=x+3 by ring,show x+1+3=x+4 by ring]
  field_simp
  ring

end Patterns.Weighted.Threshold
