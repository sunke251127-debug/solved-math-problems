import Patterns.AxisWords
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Exact counts at scores four to six

For a descending split of a four-letter extra, x = n − 12 and the three
polynomials below are the counts multiplied by 5!, 6! and 7!. The shift
ensures that every upper argument of a binomial coefficient is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
variable {Z : ℝ} (w : Family Z)

def left (x z : ℝ) : ℝ :=
    (z^2 + 12*z + 16)*x^5 +
    (30*z^2 + 300*z + 320)*x^4 +
    (355*z^2 + 3000*z + 2640)*x^3 +
    (2070*z^2 + 15000*z + 11200)*x^2 +
    (5944*z^2 + 37488*z + 24344)*x +
    6720*z^2 + 37440*z + 21600

def center (x z : ℝ) : ℝ :=
    (6*z^2 + 32*z + 32)*x^6 +
    (144*z^2 + 576*z + 384)*x^5 +
    (1410*z^2 + 4400*z + 2240)*x^4 +
    (7200*z^2 + 18240*z + 7680)*x^3 +
    (20184*z^2 + 43088*z + 15728)*x^2 +
    (29376*z^2 + 54624*z + 17856)*x +
    17280*z^2 + 28800*z + 8640

def right (x z : ℝ) : ℝ :=
    (z^3 + 24*z^2 + 80*z + 64)*x^7 +
    (21*z^3 + 336*z^2 + 560*z)*x^6 +
    (175*z^3 + 1932*z^2 + 2240*z + 1120)*x^5 +
    (735*z^3 + 5880*z^2 + 5600*z)*x^4 +
    (1624*z^3 + 9996*z^2 + 8120*z + 3136)*x^3 +
    (1764*z^3 + 8904*z^2 + 6440*z)*x^2 +
    (720*z^3 + 3168*z^2 + 2160*z + 720)*x

private theorem down (hb : w.base = true) (hs : w.start = true) (hp : w.a + w.b = 2)
    (n k : ℕ) (hn : 1 ≤ n) : w.words n k = row w.model 2 (k+1) n k 0 := by
  rw [w.words_eq_entry n k hn, entry, hp]
  simp [Family.model, Family.offset, hb, hs]

private theorem expand_step (s n k a : ℕ) :
    row w.model 2 s n (k+2) a =
      row w.model 2 s n (k+1) (a+1) + row w.model 2 s n (k+1) (a+2) +
        w.z * row w.model 2 s n k (a+2) := by
  rw [row, Finset.sum_range_succ, Finset.sum_range_one, add_zero]
  rfl

private theorem expand1 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 1 a =
      shifted n s (a+1) +
      shifted n s (a+2) := by
  rw [row, Finset.sum_range_succ, Finset.sum_range_one, he, zero_mul, add_zero, add_zero]

private theorem expand2 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 2 a =
      (w.z + 1) * shifted n s (a+2) +
      2 * shifted n s (a+3) +
      shifted n s (a+4) := by
  rw [expand_step w s n 0]
  rw [show row w.model 2 s n 0 (a+2) = shifted n s (a+2) by rw [row]]
  simp only [expand1 w he, Nat.add_assoc, Nat.reduceAdd]
  ring

private theorem expand3 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 3 a =
      (2*w.z + 1) * shifted n s (a+3) +
      (2*w.z + 3) * shifted n s (a+4) +
      3 * shifted n s (a+5) +
      shifted n s (a+6) := by
  rw [expand_step w s n 1]
  simp only [expand2 w he, expand1 w he, Nat.add_assoc, Nat.reduceAdd]
  ring

private theorem expand4 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 4 a =
      (w.z^2 + 3*w.z + 1) * shifted n s (a+4) +
      (6*w.z + 4) * shifted n s (a+5) +
      (3*w.z + 6) * shifted n s (a+6) +
      4 * shifted n s (a+7) +
      shifted n s (a+8) := by
  rw [expand_step w s n 2]
  simp only [expand3 w he, expand2 w he, Nat.add_assoc, Nat.reduceAdd]
  ring

private theorem expand5 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 5 a =
      (3*w.z^2 + 4*w.z + 1) * shifted n s (a+5) +
      (3*w.z^2 + 12*w.z + 5) * shifted n s (a+6) +
      (12*w.z + 10) * shifted n s (a+7) +
      (4*w.z + 10) * shifted n s (a+8) +
      5 * shifted n s (a+9) +
      shifted n s (a+10) := by
  rw [expand_step w s n 3]
  simp only [expand4 w he, expand3 w he, Nat.add_assoc, Nat.reduceAdd]
  ring

private theorem expand6 (he : w.model.boundary = 0) (s n a : ℕ) :
    row w.model 2 s n 6 a =
      (w.z^3 + 6*w.z^2 + 5*w.z + 1) * shifted n s (a+6) +
      (12*w.z^2 + 20*w.z + 6) * shifted n s (a+7) +
      (6*w.z^2 + 30*w.z + 15) * shifted n s (a+8) +
      (20*w.z + 20) * shifted n s (a+9) +
      (5*w.z + 15) * shifted n s (a+10) +
      6 * shifted n s (a+11) +
      shifted n s (a+12) := by
  rw [expand_step w s n 4]
  simp only [expand5 w he, expand4 w he, Nat.add_assoc, Nat.reduceAdd]
  ring

private theorem choose5 (n : ℕ) :
    (n.choose 5 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)*(n-4 : ℝ)/120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval 4, descPochhammer_succ_eval 3,
    descPochhammer_succ_eval 2, descPochhammer_succ_eval 1,
    descPochhammer_succ_eval 0]
  norm_num [Nat.factorial]

private theorem choose6 (n : ℕ) :
    (n.choose 6 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)*(n-4 : ℝ)*(n-5 : ℝ)/720 := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval 5, descPochhammer_succ_eval 4,
    descPochhammer_succ_eval 3, descPochhammer_succ_eval 2,
    descPochhammer_succ_eval 1, descPochhammer_succ_eval 0]
  norm_num [Nat.factorial]

private theorem choose7 (n : ℕ) :
    (n.choose 7 : ℝ) = n*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)*(n-4 : ℝ)*(n-5 : ℝ)*(n-6 : ℝ)/5040 := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval 6, descPochhammer_succ_eval 5,
    descPochhammer_succ_eval 4, descPochhammer_succ_eval 3,
    descPochhammer_succ_eval 2, descPochhammer_succ_eval 1, descPochhammer_succ_eval 0]
  norm_num [Nat.factorial]

set_option maxHeartbeats 2000000 in
theorem three_entries (hb : w.base = true) (hs : w.start = true) (hp : w.a + w.b = 2)
    (x : ℕ) :
    w.words (x+12) 4 = left x w.z / 120 ∧
    w.words (x+12) 5 = center x w.z / 720 ∧
    w.words (x+12) 6 = right x w.z / 5040 := by
  have he : w.model.boundary = 0 := by simp [Family.model, hb, hs]
  simp only [down w hb hs hp (x+12) _ (by omega : 1 ≤ x+12), expand4 w he, expand5 w he,
    expand6 w he, shifted, Nat.zero_add, Nat.reduceAdd]
  simp (disch := omega) only [if_pos, Nat.add_sub_assoc, Nat.reduceSub]
  simp only [choose5, choose6, choose7, left, center, right]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

end Patterns.Weighted.Fifth
