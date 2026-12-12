import Patterns.WordModel

namespace Patterns.TwoRun

/-- The consecutive factor consisting of exactly `a` zeros and then `b` ones. -/
def factor (a b : Nat) : List Bool :=
  List.replicate a false ++ List.replicate b true

/-- Count at every starting position, advancing only one bit even after a hit. -/
def occurrences (needle : List Bool) : List Bool → Nat
  | [] => 0
  | bit :: xs =>
      (if needle.isPrefixOf (bit :: xs) then 1 else 0) + occurrences needle xs

/-- Total number of literal occurrences of `10` and `0^a 1^b`. -/
def score (a b : Nat) (xs : List Bool) : Nat :=
  occurrences [true, false] xs + occurrences (factor a b) xs

/-- Length-`n` words ending in one and having score `k`. The lengths `a,b`
    are the actual exponents in the factor, not shifted parameters. -/
def count (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k => wordSum n (fun p => if score a b (p ++ [true]) = k then 1 else 0)

theorem factor_length (a b : Nat) : (factor a b).length = a+b := by
  simp [factor]

theorem score_zero (a b : Nat) (xs : List Bool) :
    score (a+1) b (false :: xs) =
      (if (factor a b).isPrefixOf xs then 1 else 0) + score (a+1) b xs := by
  unfold score
  simp only [occurrences]
  simp [factor, List.replicate_succ, List.isPrefixOf_cons₂, Nat.add_left_comm]

theorem score_one (a b : Nat) (xs : List Bool) :
    score (a+1) b (true :: xs) =
      (if [false].isPrefixOf xs then 1 else 0) + score (a+1) b xs := by
  unfold score
  simp only [occurrences]
  simp [factor, List.replicate_succ, List.isPrefixOf_cons₂, Nat.add_assoc]

theorem score_one_two (xs : List Bool) : score 1 2 xs = Patterns.patternScore xs := by
  induction xs with
  | nil => rfl
  | cons bit xs ih =>
    cases bit
    · rw [score_zero, ih]
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases y
        · rfl
        · cases ys with
          | nil => rfl
          | cons z zs => cases z <;> rfl
    · rw [score_one, ih]
      cases xs with
      | nil => rfl
      | cons y ys => cases y <;> rfl

theorem count_one_two (n k : Nat) : count 1 2 n k = Patterns.wordCount n k := by
  cases n with
  | zero => rfl
  | succ n => simp [count, Patterns.wordCount, score_one_two]

private theorem short_zeros (a b i : Nat) (hi : i ≤ a) (xs : List Bool) :
    (factor (a+1) b).isPrefixOf (List.replicate i false ++ true :: xs) = false := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      simpa only [factor, List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
        using ih a (by omega)

private theorem drop_zeros (a b i : Nat) (hi : i ≤ a) (xs : List Bool) :
    score (a+1) b (List.replicate i false ++ true :: xs) =
      score (a+1) b (true :: xs) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [List.replicate_succ, List.cons_append, score_zero, short_zeros a b i (by omega)]
      simpa using ih (by omega)

private theorem drop_ones (a b i : Nat) (xs : List Bool) :
    score (a+1) b (List.replicate i true ++ true :: xs) =
      score (a+1) b (true :: xs) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, score_one]
    have h : [false].isPrefixOf (List.replicate i true ++ true :: xs) = false := by
      cases i <;> rfl
    simpa [h] using ih

/-- After removing the first bit of a matching factor, its remaining prefix
    contributes exactly the same score as its last one. The tail is arbitrary. -/
theorem score_hit_tail (a b : Nat) (xs : List Bool) :
    score (a+1) (b+1) (factor a b ++ true :: xs) =
      score (a+1) (b+1) (true :: xs) := by
  unfold factor
  rw [List.append_assoc]
  cases b with
  | zero => exact drop_zeros a 1 a (Nat.le_refl a) xs
  | succ b =>
    rw [List.replicate_succ, List.cons_append, drop_zeros a _ a (Nat.le_refl a)]
    exact drop_ones a (b+2) (b+1) xs

/-- A full occurrence contributes one and leaves the boundary to the next
    block intact, including a possible `10` at the join. -/
theorem score_hit (a b : Nat) (xs : List Bool) :
    score (a+1) (b+1) (factor (a+1) (b+1) ++ xs) =
      1 + score (a+1) (b+1) (true :: xs) := by
  have h : factor a (b+1) ++ xs = factor a b ++ true :: xs := by
    simp [factor, List.replicate_succ']
  change score (a+1) (b+1) (false :: (factor a (b+1) ++ xs)) = _
  rw [score_zero]
  have pref : (factor a (b+1)).isPrefixOf (factor a (b+1) ++ xs) = true := by
    generalize factor a (b+1) = ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih]
  rw [pref, h, score_hit_tail]
  rfl


private def prefixSum (r : List Bool) (n : Nat) (f : List Bool → Nat) :=
  wordSum n (fun p => if r.isPrefixOf (p ++ [true]) then f (p ++ [true]) else 0)

private theorem prefix_cons (x : Bool) (r : List Bool) (n : Nat) (f : List Bool → Nat) :
    prefixSum (x :: r) (n+1) f = prefixSum r n (fun w => f (x :: w)) := by
  cases x <;> simp [prefixSum, wordSum, List.isPrefixOf_cons₂]

private theorem prefix_strip (r : List Bool) (n : Nat) (f : List Bool → Nat) :
    prefixSum (r ++ [true]) n f =
    if r.length ≤ n then prefixSum [true] (n-r.length) (fun w => f (r ++ w)) else 0 := by
  induction r generalizing n f with
  | nil => simp
  | cons x r ih =>
    cases n with
    | zero =>
      have h : (r ++ [true]).isPrefixOf [] = false := by cases r <;> rfl
      simp [prefixSum, wordSum, List.isPrefixOf_cons₂, h]
    | succ n => simp [prefix_cons, ih]

/-- Score sums restricted to either possible first bit. The last bit is
    always one, so the full length is `n+1`. -/
def part (a b : Nat) (bit : Bool) (n : Nat) (f : Nat → Nat) : Nat :=
  prefixSum [bit] n (fun w => f (score a b w))

private theorem split_first (a b n : Nat) (f : Nat → Nat) :
    wordSum n (fun p => f (score a b (p ++ [true]))) =
    part a b false n f + part a b true n f := by
  unfold part prefixSum
  rw [← wordSum_add]
  apply wordSum_congr_length
  intro p _
  cases p with
  | nil => simp
  | cons x xs => cases x <;> simp [List.isPrefixOf_cons₂]

theorem count_split (a b n k : Nat) :
    count a b (n+1) k = part a b false n (fun i => if i = k then 1 else 0) +
      part a b true n (fun i => if i = k then 1 else 0) :=
  split_first a b n (fun i => if i = k then 1 else 0)

/-- Prepending one creates a new occurrence precisely for a zero-headed tail. -/
theorem part_one (a b n : Nat) (f : Nat → Nat) :
    part (a+1) (b+1) true (n+1) f =
      part (a+1) (b+1) false n (fun i => f (1+i)) + part (a+1) (b+1) true n f := by
  unfold part
  rw [prefix_cons]
  unfold prefixSum
  rw [← wordSum_add]
  apply wordSum_congr_length
  intro p _
  cases p with
  | nil => simp [score_one, List.isPrefixOf_cons₂]
  | cons x xs => cases x <;> simp [score_one, List.isPrefixOf_cons₂]

/-- Tail contribution when the prepended zero completes the longer factor. -/
private def hits (a b n : Nat) (f : Nat → Nat) : Nat :=
  prefixSum (factor a (b+1)) n (fun w => f (score (a+1) (b+1) w))

private theorem hits_eval (a b n : Nat) (f : Nat → Nat) :
    hits a b n f =
    if a+b ≤ n then part (a+1) (b+1) true (n-(a+b)) f else 0 := by
  unfold hits
  have h : factor a (b+1) = factor a b ++ [true] := by
    simp [factor, List.replicate_succ']
  rw [h, prefix_strip, factor_length]
  split
  · unfold part prefixSum
    apply wordSum_congr_length
    intro p _
    cases p with
    | nil => simp [score_hit_tail]
    | cons x xs => cases x <;> simp [List.isPrefixOf_cons₂, score_hit_tail]
  · rfl

private theorem part_zero_hits (a b n : Nat) (f : Nat → Nat) :
    part (a+1) (b+1) false (n+1) f + hits a b n f =
      (part (a+1) (b+1) false n f + part (a+1) (b+1) true n f) +
      hits a b n (fun i => f (1+i)) := by
  rw [← split_first]
  unfold part hits
  rw [prefix_cons]
  unfold prefixSum
  rw [← wordSum_add, ← wordSum_add]
  apply wordSum_congr_length
  intro p _
  simp only [List.isPrefixOf_nil_left, if_true, score_zero]
  split <;> simp [Nat.add_comm]

/-- Prepending zero changes only the matching tails. Keeping the old
    contribution on the left avoids subtraction of natural numbers. -/
theorem part_zero (a b n : Nat) (f : Nat → Nat) :
    part (a+1) (b+1) false (n+1) f +
      (if a+b ≤ n then part (a+1) (b+1) true (n-(a+b)) f else 0) =
      (part (a+1) (b+1) false n f + part (a+1) (b+1) true n f) +
      (if a+b ≤ n then part (a+1) (b+1) true (n-(a+b)) (fun i => f (1+i)) else 0) := by
  simpa only [hits_eval] using part_zero_hits a b n f


/-- Equidistribution also holds separately for each first bit. The proof
    is by induction on length with an arbitrary test function on scores. -/
theorem part_eq_of_add_eq {a b c d : Nat} (hs : a+b = c+d)
    (n : Nat) (bit : Bool) (f : Nat → Nat) :
    part (a+1) (b+1) bit n f = part (c+1) (d+1) bit n f := by
  induction n using Nat.strongRecOn generalizing bit f with
  | ind n ih =>
    cases n with
    | zero =>
      cases bit <;> simp [part, prefixSum, wordSum, score_one, List.isPrefixOf_cons₂]
      rfl
    | succ n =>
      have prev := ih n (by omega)
      cases bit with
      | true =>
        rw [part_one, part_one, prev false, prev true]
      | false =>
        have h := part_zero a b n f
        rw [prev false, prev true, hs] at h
        have earlier := ih (n-(c+d)) (by omega) true
        simp only [earlier] at h
        exact Nat.add_right_cancel (h.trans (part_zero c d n f).symm)

/-- Every positive split of a fixed length into zeros and ones gives the
    same score distribution, at every word length and every column. -/
theorem count_eq_of_add_eq {a b c d : Nat} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hs : a+b = c+d) (n k : Nat) :
    count a b n k = count c d n k := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      cases c with
      | zero => omega
      | succ c =>
        cases d with
        | zero => omega
        | succ d =>
          cases n with
          | zero => rfl
          | succ n =>
            have h : a+b = c+d := by omega
            rw [count_split, count_split, part_eq_of_add_eq h, part_eq_of_add_eq h]

/-- The factor `001` therefore gives the same distribution as `011`. -/
theorem count_two_one (n k : Nat) : count 2 1 n k = Patterns.wordCount n k :=
  (count_eq_of_add_eq (a := 2) (b := 1) (c := 1) (d := 2)
    (by decide) (by decide) (by decide) (by decide) rfl n k).trans (count_one_two n k)

end Patterns.TwoRun
