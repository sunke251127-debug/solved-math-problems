import Patterns.WeightedWords
import Patterns.WeightedRows

/-! Bijection at the level of counts: the four literal distributions and
the four diagonals of the same weighted binomial kernel agree exactly. -/

noncomputable section
namespace Patterns.Weighted

variable {Z : ℝ} (m : Model Z)

private theorem up_parts (a b : ℕ) (hp : 1 ≤ a+b) (n k : ℕ) :
    part false false a b n k m.z = plain m (a+b) (k+1) n k ∧
    part false true a b n k m.z = plain m (a+b) k n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp [part_initial, plain_init m _ _ _ hp]
    | succ n =>
      have prev := ih n (by omega)
      have short := ih (n-(a+b)) (by omega)
      constructor
      · have ht := start_step false a b n k m.z
        simp only [Bool.not_false, (prev k).1, (prev k).2, (short k).2,
          (short (k-1)).2] at ht
        exact add_right_cancel (ht.trans (plain_step m _ n k k le_rfl).symm)
      · have ht := other_step false a b n k m.z
        simp only [Bool.not_false, (prev k).2, (prev (k-1)).1] at ht
        cases k with
        | zero => simpa [plain, row, shifted] using ht
        | succ k =>
          rw [plain_pascal]
          simpa only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, add_comm] using ht

private theorem down_parts (a b : ℕ) (hp : 1 ≤ a+b) (n k : ℕ) :
    part true true a b n k m.z = plain m (a+b) k n k ∧
    part true false a b n k m.z = if k = 0 then 0 else plain m (a+b) (k-1) n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => cases k <;> simp [part_initial, plain_init m _ _ _ hp]
    | succ n =>
      have prev := ih n (by omega)
      have short := ih (n-(a+b)) (by omega)
      constructor
      · have ht := start_step true a b n k m.z
        simp only [Bool.not_true, (prev k).1, (prev k).2, (short k).2,
          (short (k-1)).2] at ht
        cases k with
        | zero => simpa [plain, row, shifted] using ht
        | succ j =>
          have hs := plain_step m (a+b) n j (j+1) (by omega)
          by_cases hj : j = 0
          · subst j
            simp at ht hs
            exact add_right_cancel (ht.trans hs.symm)
          · simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, hj] at ht hs
            exact add_right_cancel (ht.trans hs.symm)
      · have ht := other_step true a b n k m.z
        simp only [Bool.not_true, (prev k).2, (prev (k-1)).1] at ht
        cases k with
        | zero => simpa using ht
        | succ k =>
          simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, plain_pascal]
          simpa only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, add_comm] using ht

/-- In this structure a and b denote the two exponents minus one.
The base transition is [base,!base]. The second factor starts in start. -/
structure Family (Z : ℝ := 1) where
  base : Bool
  start : Bool
  a : ℕ
  b : ℕ
  hp : 1 ≤ a+b
  z : ℝ
  hz : 0 ≤ z
  hz' : z ≤ Z

namespace Family

variable {Z : ℝ} (w : Family Z)

def model : Model Z where
  p := w.a+w.b
  z := w.z
  boundary := if w.base = w.start then 0 else 1
  rowShift := if w.base && !w.start then 1 else 0
  degreeShift := if w.base && w.start then 1 else 0
  hp := by exact_mod_cast w.hp
  hz := w.hz
  hz' := w.hz'
  hb := by split <;> simp

def offset : ℕ := if w.base = w.start then 0 else 1

def words (n k : ℕ) : ℝ := count w.base w.start (w.a+1) (w.b+1) w.z n k

private theorem shape (n k : ℕ) :
    words w (n+1) k =
      row w.model (w.a+w.b) (k+w.model.degreeShift) (n+1-w.offset) (k+w.model.rowShift) 0 := by
  let M := w.model
  have hU := up_parts M w.a w.b w.hp n
  have hD := down_parts M w.a w.b w.hp n
  have hz : M.z = w.z := rfl
  simp only [hz] at hU hD
  unfold words
  rw [row_decomp]
  have hb : w.model.boundary = if w.base = w.start then 0 else 1 := rfl
  have hd : w.model.degreeShift = if w.base && w.start then 1 else 0 := rfl
  have hr : w.model.rowShift = if w.base && !w.start then 1 else 0 := rfl
  rw [hb, hd, hr, offset]
  cases hv : w.base <;> cases hu : w.start
  · rw [count_up, (hU k).2, (hU (k-1)).1]
    cases k with
    | zero => simp [plain, row, shifted]
    | succ k => simp [M, plain_pascal]
  · have hc := count_reverse true w.a w.b n k w.z
    simp only [Bool.not_true, (hD k).1, (hD k).2] at hc
    simpa [M] using hc
  · have hc := count_reverse false w.a w.b n k w.z
    simp only [Bool.not_false, (hU k).1, (hU k).2] at hc
    simpa [M] using hc
  · rw [count_down, (hD k).1, (hD (k+1)).2]
    simp [M, plain_pascal, add_comm]

/-- Literal overlapping counts agree with the weighted binomial model at
every positive length, including the zero column and empty support. -/
theorem words_eq_entry (n k : ℕ) (hn : 1 ≤ n) :
    words w n k = entry w.model (w.a+w.b) w.offset n k := by
  obtain ⟨j, rfl⟩ : ∃ j, n=j+1 := ⟨n-1, by omega⟩
  have ho : w.offset ≤ j+1 := by unfold offset; split <;> omega
  rw [shape, entry, row_shift w.model _ _ (j+1) _ w.offset, if_pos ho]

end Family
end Patterns.Weighted
