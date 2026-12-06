import EditCode.Model

namespace EditCode

/-- Global injective relabelings preserve every Levenshtein distance. -/
theorem editDistance_map (f : Digit → Digit) (inj : ∀ a b, f a = f b → a = b)
    (xs ys : List Digit) : editDistance (xs.map f) (ys.map f) = editDistance xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      have iffxy : f x = f y ↔ x = y := ⟨inj _ _, congrArg f⟩
      simp only [List.map_cons, editDistance_cons_cons (f x) (f y), editDistance_cons_cons x y]
      have h1 := ih ys
      have h2 := ih (y :: ys)
      simp only [List.map_cons] at h2 ihy
      rw [h1,h2,ihy]
      simp [iffxy]

private inductive Alignment : List Digit → List Digit → Nat → Prop
  | nil : Alignment [] [] 0
  | pair (a b : Digit) (h : Alignment xs ys n) :
      Alignment (a :: xs) (b :: ys) (n + (if a = b then 0 else 1))
  | del (a : Digit) (h : Alignment xs ys n) : Alignment (a :: xs) ys (n + 1)
  | ins (b : Digit) (h : Alignment xs ys n) : Alignment xs (b :: ys) (n + 1)

private theorem delete_le (a : Digit) (xs ys : List Digit) :
    editDistance (a :: xs) ys ≤ editDistance xs ys + 1 := by
  cases ys with
  | nil => simp
  | cons b ys => rw [editDistance_cons_cons]; omega

private theorem insert_le (b : Digit) (xs ys : List Digit) :
    editDistance xs (b :: ys) ≤ editDistance xs ys + 1 := by
  cases xs with
  | nil => simp
  | cons a xs => rw [editDistance_cons_cons]; omega

private theorem Alignment.sound {xs ys n} (h : Alignment xs ys n) :
    editDistance xs ys ≤ n := by
  induction h with
  | nil => decide
  | pair a b _ ih => rw [editDistance_cons_cons]; omega
  | del a _ ih => exact Nat.le_trans (delete_le a _ _) (Nat.add_le_add_right ih 1)
  | ins b _ ih => exact Nat.le_trans (insert_le b _ _) (Nat.add_le_add_right ih 1)

private theorem aligned_empty_left (ys : List Digit) : Alignment [] ys ys.length := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih => exact .ins y ih

private theorem aligned_empty_right (xs : List Digit) : Alignment xs [] xs.length := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .del x ih

private theorem at_min {p : Nat → Prop} {a b : Nat} (ha : p a) (hb : p b) :
    p (min a b) := by
  rcases Nat.le_total a b with h | h
  · simpa [Nat.min_eq_left h] using ha
  · simpa [Nat.min_eq_right h] using hb

private theorem attained (xs ys : List Digit) : Alignment xs ys (editDistance xs ys) := by
  induction xs generalizing ys with
  | nil => exact aligned_empty_left ys
  | cons x xs ih =>
    induction ys with
    | nil => simpa using aligned_empty_right (x :: xs)
    | cons y ys ihy =>
      rw [editDistance_cons_cons]
      apply at_min
      · exact .pair x y (ih ys)
      · apply at_min
        · exact .del x (ih (y :: ys))
        · exact .ins y ihy

private theorem Alignment.append {xs ys n us vs k}
    (h : Alignment xs ys n) (t : Alignment us vs k) :
    Alignment (xs ++ us) (ys ++ vs) (n + k) := by
  induction h with
  | nil => simpa using t
  | pair a b _ ih =>
    simpa [Nat.add_right_comm] using (Alignment.pair a b ih)
  | del a _ ih => simpa [Nat.add_right_comm] using (Alignment.del a ih)
  | ins b _ ih => simpa [Nat.add_right_comm] using (Alignment.ins b ih)

private theorem Alignment.reverse {xs ys n} (h : Alignment xs ys n) :
    Alignment xs.reverse ys.reverse n := by
  induction h with
  | nil => exact .nil
  | pair a b _ ih =>
    simpa [List.reverse_cons] using ih.append (Alignment.pair a b .nil)
  | del a _ ih => simpa [List.reverse_cons] using ih.append (Alignment.del a .nil)
  | ins b _ ih => simpa [List.reverse_cons] using ih.append (Alignment.ins b .nil)

theorem editDistance_reverse (xs ys : List Digit) :
    editDistance xs.reverse ys.reverse = editDistance xs ys := by
  apply Nat.le_antisymm (attained xs ys).reverse.sound
  simpa using (attained xs.reverse ys.reverse).reverse.sound

end EditCode
