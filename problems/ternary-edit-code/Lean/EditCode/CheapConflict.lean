import EditCode.PrefixDistance

namespace EditCode

private def hammingCost : List Digit → List Digit → Nat
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => hammingCost xs ys + (if x = y then 0 else 1)

private theorem edit_le_hamming (xs ys : List Digit) :
    editDistance xs ys ≤ hammingCost xs ys := by
  induction xs generalizing ys with
  | nil => simp [hammingCost]
  | cons a xs ih =>
    cases ys with
    | nil => simp [hammingCost]
    | cons b ys =>
      rw [editDistance_cons_cons, hammingCost]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right (ih ys) _)

private inductive Deletes : List Digit → List Digit → Prop
  | head (a) (xs) : Deletes (a :: xs) xs
  | keep (a) {xs zs} : Deletes xs zs → Deletes (a :: xs) (a :: zs)

private theorem Deletes.length {xs zs : List Digit} (h : Deletes xs zs) :
    xs.length = zs.length + 1 := by induction h <;> simp_all

private theorem Deletes.bound {xs zs : List Digit} (h : Deletes xs zs) (ys : List Digit) :
    editDistance xs ys ≤ editDistance zs ys + 1 := by
  induction h generalizing ys with
  | head a xs => exact editDistance_add_left_le _ _ _
  | @keep a xs zs h ih =>
    induction ys with
    | nil => simp [h.length]
    | cons b ys jh =>
      have h₁ := ih ys
      have h₂ := ih (b :: ys)
      rw [editDistance_cons_cons, editDistance_cons_cons a b zs ys]
      omega

private def deletions : List Digit → List (List Digit)
  | [] => []
  | a :: xs => xs :: (deletions xs).map (a :: ·)

private theorem deletes_of_mem {xs zs : List Digit} (h : zs ∈ deletions xs) :
    Deletes xs zs := by
  induction xs generalizing zs with
  | nil => simp [deletions] at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .head _ _
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact .keep _ (ih hz)

/-- Explicit witnesses for at most two edits: substitutions in place or one
    deletion from each word to reach an identical intermediate string. -/
def close (a b : Word) : Bool :=
  let xs := digits a
  let ys := digits b
  decide (hammingCost xs ys ≤ 2) ||
    (deletions xs).any (fun z => (deletions ys).contains z)

theorem close_sound {a b : Word} (h : close a b = true) : fastDistance a b < 3 := by
  rw [fastDistance_eq]
  change editDistance (digits a) (digits b) < 3
  simp only [close, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ham | hd
  ·
    have bound := edit_le_hamming (digits a) (digits b)
    omega
  · obtain ⟨z, hx, hy⟩ := List.any_eq_true.mp hd
    have lo := (deletes_of_mem hx).bound (digits b)
    have hi := (deletes_of_mem (List.contains_iff_mem.mp hy)).bound z
    rw [editDistance_self] at hi
    rw [editDistance_comm z (digits b)] at lo
    omega

end EditCode
