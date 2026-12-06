import EditCode.Model

namespace EditCode

theorem editDistance_add_left_le (a : Digit) (xs ys : List Digit) :
    editDistance (a :: xs) ys ≤ editDistance xs ys + 1 := by
  cases ys with
  | nil => simp
  | cons b ys =>
    rw [editDistance_cons_cons]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem editDistance_remove_right_le (xs ys : List Digit) (a : Digit) :
    editDistance xs ys ≤ editDistance xs (a :: ys) + 1 := by
  induction xs generalizing ys with
  | nil => simp; omega
  | cons b xs ih =>
    have hb := editDistance_add_left_le b xs ys
    have ha := ih ys
    rw [editDistance_cons_cons]
    omega

/-- Removing the same leading trit from both words preserves edit distance. -/
theorem editDistance_cancel_prefix (a : Digit) (xs ys : List Digit) :
    editDistance (a :: xs) (a :: ys) = editDistance xs ys := by
  have hr := editDistance_remove_right_le xs ys a
  have hl := editDistance_remove_right_le ys xs a
  rw [editDistance_comm ys xs, editDistance_comm ys (a :: xs)] at hl
  simpa [editDistance_cons_cons] using
    Nat.min_eq_left (Nat.le_min.mpr ⟨hr, hl⟩)

end EditCode
