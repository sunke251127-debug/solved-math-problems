import Nine.Triple
import Mathlib.Data.Nat.Bits

namespace Nine

/-- Bit zero labels the first triple. A set bit records a successful predicate. -/
def mark (xs : List Triple) (p : Triple → Bool) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => Nat.bit (p x) (mark rest p)

/-- Bitwise union of the third-triple supports of the available rows. -/
def unionMarks (rows : List α) (bits : α → Nat) : Nat :=
  match rows with
  | [] => 0
  | row :: rest => bits row ||| unionMarks rest bits

private theorem mark_get {xs : List Triple} (p : Triple → Bool) {i : Nat} {x : Triple}
    (h : xs[i]? = some x) : (mark xs p).testBit i = p x := by
  induction xs generalizing i with
  | nil => simp at h
  | cons t ts ih =>
    cases i with
    | zero =>
      have e : t = x := by simpa using h
      simp only [mark, Nat.testBit_bit_zero, e]
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (ih (by simpa using h))

private theorem exists_of_union (rows : List α) (bits : α → Nat) (i : Nat)
    (h : (unionMarks rows bits).testBit i = true) : ∃ r ∈ rows, (bits r).testBit i = true := by
  induction rows with
  | nil => simp [unionMarks] at h
  | cons r rs ih =>
    have hor : (bits r).testBit i = true ∨ (unionMarks rs bits).testBit i = true := by
      simpa [unionMarks, Nat.testBit_or] using h
    rcases hor with hr | ht
    · exact ⟨r, by simp, hr⟩
    · obtain ⟨u, hu, hit⟩ := ih ht
      exact ⟨u, by simp [hu], hit⟩

/-- A successful bitwise inclusion yields a concrete row for each required triple. -/
theorem covered_by_row {xs : List Triple} {rows : List α} {need : Triple → Bool}
    {hit : α → Triple → Bool}
    (ok : (mark xs need &&& unionMarks rows (fun r => mark xs (hit r))) = mark xs need)
    {c : Triple} (hc : c ∈ xs) (hn : need c = true) : ∃ r ∈ rows, hit r c = true := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have hk := congrArg (fun n : Nat => n.testBit i) ok
  change (mark xs need &&& _).testBit i = (mark xs need).testBit i at hk
  rw [Nat.testBit_and, mark_get need hi, hn, Bool.true_and] at hk
  obtain ⟨r, hr, hh⟩ := exists_of_union rows _ i hk
  exact ⟨r, hr, (mark_get (hit r) hi).symm.trans hh⟩

end Nine
