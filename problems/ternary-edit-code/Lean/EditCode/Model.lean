import Std

namespace EditCode

abbrev Digit := Fin 3
abbrev Word := Fin 729

private def unpackLow : Nat → Nat → List Digit
  | 0, _ => []
  | k + 1, n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩ :: unpackLow k (n / 3)

private def packLow : List Digit → Nat
  | [] => 0
  | d :: ds => d.val + 3 * packLow ds

/-- Six base-three digits, with the most significant digit first. -/
def digits (w : Word) : List Digit := (unpackLow 6 w.val).reverse

private theorem unpackLow_length (k n : Nat) : (unpackLow k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [unpackLow, ih]

@[simp] theorem digits_length (w : Word) : (digits w).length = 6 := by
  simp [digits, unpackLow_length]

private theorem packLow_lt (xs : List Digit) : packLow xs < 3 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [packLow, List.length_cons, Nat.pow_succ]
    have hx := x.isLt
    omega

private theorem unpackLow_packLow (xs : List Digit) :
    unpackLow xs.length (packLow xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := x.isLt
    have hmod : (x.val + 3 * packLow xs) % 3 = x.val := by omega
    have hdiv : (x.val + 3 * packLow xs) / 3 = packLow xs := by omega
    simp [unpackLow, packLow, hmod, hdiv, ih]

private theorem packLow_unpackLow (k n : Nat) (hn : n < 3 ^ k) :
    packLow (unpackLow k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    simp only [unpackLow, packLow]
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hn
    have hdiv : n / 3 < 3 ^ k := by omega
    simp only [unpackLow, packLow, ih _ hdiv]
    omega

theorem digits_inj {u v : Word} (h : digits u = digits v) : u = v := by
  have hp := congrArg (fun xs => packLow xs.reverse) h
  simp only [digits, List.reverse_reverse] at hp
  have hu : u.val < 3 ^ 6 := u.isLt
  have hv : v.val < 3 ^ 6 := v.isLt
  rw [packLow_unpackLow 6 _ hu, packLow_unpackLow 6 _ hv] at hp
  exact Fin.ext hp

theorem digits_surj (xs : List Digit) (h : xs.length = 6) :
    ∃ w : Word, digits w = xs := by
  have hl : xs.reverse.length = 6 := by simpa using h
  have hb := packLow_lt xs.reverse
  rw [hl] at hb
  refine ⟨⟨packLow xs.reverse, hb⟩, ?_⟩
  have hi := unpackLow_packLow xs.reverse
  rw [hl] at hi
  simp [digits, hi]

/-- The row for `a :: xs`, given the distances from `xs`. The three
    possibilities align the leading symbols, delete one, or insert one. -/
private def nextRow (previous : List Digit → Nat) (emptyCost : Nat) (a : Digit) :
    List Digit → Nat
  | [] => emptyCost
  | b :: bs =>
    min (previous bs + (if a = b then 0 else 1))
        (min (previous (b :: bs) + 1) (nextRow previous emptyCost a bs + 1))

/-- Unit-cost Levenshtein distance, specified by its standard recurrence. -/
def editDistance : List Digit → List Digit → Nat
  | [] => List.length
  | a :: xs => nextRow (editDistance xs) (xs.length + 1) a

@[simp] theorem editDistance_nil_left (ys : List Digit) :
    editDistance [] ys = ys.length := rfl

@[simp] theorem editDistance_nil_right (xs : List Digit) :
    editDistance xs [] = xs.length := by cases xs <;> rfl

theorem editDistance_cons_cons (a b : Digit) (xs ys : List Digit) :
    editDistance (a :: xs) (b :: ys) =
      min (editDistance xs ys + (if a = b then 0 else 1))
          (min (editDistance xs (b :: ys) + 1) (editDistance (a :: xs) ys + 1)) := rfl

@[simp] theorem editDistance_self (xs : List Digit) : editDistance xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [editDistance_cons_cons, ih]

theorem editDistance_comm (xs ys : List Digit) :
    editDistance xs ys = editDistance ys xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    induction ys with
    | nil => simp
    | cons b ys jh =>
      rw [editDistance_cons_cons, editDistance_cons_cons b a,
          ih ys, ih (b :: ys), jh]
      by_cases hab : a = b
      · simp [hab, Nat.min_comm]
      · simp [hab, Ne.symm hab, Nat.min_comm]

def distance (x y : Word) : Nat := editDistance (digits x) (digits y)

theorem distance_comm (x y : Word) : distance x y = distance y x :=
  editDistance_comm _ _

/-- A row with one entry for each suffix, starting with the entire list. -/
private def suffixRow (f : List Digit → Nat) : List Digit → Nat × List Nat
  | [] => (f [], [])
  | b :: bs =>
    let tail := suffixRow f bs
    (f (b :: bs), tail.1 :: tail.2)

private theorem suffixRow_first (f : List Digit → Nat) (ys : List Digit) :
    (suffixRow f ys).1 = f ys := by cases ys <;> rfl

private def advance (a : Digit) (emptyCost : Nat) :
    List Digit → Nat → List Nat → Nat × List Nat
  | [], _, _ => (emptyCost, [])
  | _ :: _, _, [] => (emptyCost, [])
  | b :: bs, north, diag :: rest =>
    let west := advance a emptyCost bs diag rest
    (min (diag + (if a = b then 0 else 1)) (min (north + 1) (west.1 + 1)),
     west.1 :: west.2)

private theorem advance_eq (a : Digit) (emptyCost : Nat) (f : List Digit → Nat)
    (ys : List Digit) :
    advance a emptyCost ys (suffixRow f ys).1 (suffixRow f ys).2 =
      suffixRow (nextRow f emptyCost a) ys := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    simp only [suffixRow, advance]
    rw [ih]
    simp only [suffixRow_first, nextRow]

private def tableRow : List Digit → List Digit → Nat × List Nat
  | [], ys => suffixRow List.length ys
  | a :: xs, ys =>
    let prev := tableRow xs ys
    advance a (xs.length + 1) ys prev.1 prev.2

private theorem tableRow_eq (xs ys : List Digit) :
    tableRow xs ys = suffixRow (editDistance xs) ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [tableRow, ih, advance_eq, editDistance]

/-- A tabulation of exactly the recurrence above, with one cell per suffix pair. -/
def fastEditDistance (xs ys : List Digit) : Nat := (tableRow xs ys).1

theorem fastEditDistance_eq (xs ys : List Digit) :
    fastEditDistance xs ys = editDistance xs ys := by
  simp [fastEditDistance, tableRow_eq, suffixRow_first]

def fastDistance (x y : Word) : Nat := fastEditDistance (digits x) (digits y)

theorem fastDistance_eq (x y : Word) : fastDistance x y = distance x y := by
  exact fastEditDistance_eq _ _

def Compatible (x y : Word) : Prop := 3 ≤ distance x y
theorem Compatible.symm {x y : Word} (h : Compatible x y) : Compatible y x := by
  simpa only [Compatible, distance_comm y x] using h

instance (x y : Word) : Decidable (Compatible x y) :=
  inferInstanceAs (Decidable (3 ≤ distance x y))

def ValidCode (c : List Word) : Prop := c.Pairwise Compatible
instance (c : List Word) : Decidable (ValidCode c) :=
  inferInstanceAs (Decidable (c.Pairwise Compatible))

theorem validCode_iff_checked (c : List Word) :
    ValidCode c ↔ c.Pairwise (fun x y => 3 ≤ fastDistance x y) := by
  simp only [ValidCode, fastDistance_eq]
  rfl

theorem ValidCode.take {c : List Word} (h : ValidCode c) (n : Nat) :
    ValidCode (c.take n) := List.Pairwise.sublist (List.take_sublist n c) h

theorem ValidCode.nodup {c : List Word} (h : ValidCode c) : c.Nodup :=
  List.Pairwise.imp (by
    intro x y hxy hEq
    subst y
    simp [Compatible, distance] at hxy) h

end EditCode
