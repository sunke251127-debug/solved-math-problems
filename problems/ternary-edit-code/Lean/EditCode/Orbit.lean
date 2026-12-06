import EditCode.Isometry
import EditCode.ProfileCensus

namespace EditCode
namespace ProfileCensus

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ends_correct : ∀ w : Word,
    (digits w).head? = some (firstSymbol w) ∧ (digits w).getLast? = some (lastSymbol w) := by decide

private noncomputable def back (a : Axes) (ha : a ∈ axes) (d : Digit) : Digit :=
  Classical.choose ((axes_bijective a ha).2 d)

private theorem relabel_back (a : Axes) (ha : a ∈ axes) (d : Digit) :
    relabel a (back a ha d) = d := Classical.choose_spec ((axes_bijective a ha).2 d)

private theorem back_inj (a : Axes) (ha : a ∈ axes) (x y : Digit)
    (h : back a ha x = back a ha y) : x = y := by
  simpa only [relabel_back] using congrArg (relabel a) h

private theorem back_eq (a : Axes) (ha : a ∈ axes) (d i : Digit) :
    back a ha d = i ↔ d = relabel a i := by
  constructor
  · intro h; simpa only [relabel_back] using congrArg (relabel a) h
  · intro h; apply (axes_bijective a ha).1; simpa only [relabel_back] using h

private noncomputable def movedDigits (a : Axes) (ha : a ∈ axes) (b : Bool) (w : Word) :=
  (if b then (digits w).reverse else digits w).map (back a ha)

private theorem moved_length (a : Axes) (ha : a ∈ axes) (b : Bool) (w : Word) :
    (movedDigits a ha b w).length = 6 := by cases b <;> simp [movedDigits]

private noncomputable def move (a : Axes) (ha : a ∈ axes) (b : Bool) (w : Word) :=
  Classical.choose (digits_surj _ (moved_length a ha b w))

private theorem digits_move (a : Axes) (ha : a ∈ axes) (b : Bool) (w : Word) :
    digits (move a ha b w) = movedDigits a ha b w :=
  Classical.choose_spec (digits_surj _ (moved_length a ha b w))

private theorem move_ends (a : Axes) (ha : a ∈ axes) (b : Bool) (w : Word) :
    firstSymbol (move a ha b w) = back a ha (if b then lastSymbol w else firstSymbol w) ∧
    lastSymbol (move a ha b w) = back a ha (if b then firstSymbol w else lastSymbol w) := by
  obtain ⟨h1,h2⟩ := ends_correct (move a ha b w)
  obtain ⟨f,l⟩ := ends_correct w
  rw [digits_move] at h1 h2
  cases b <;> simp [movedDigits, f, l] at h1 h2 ⊢ <;> exact ⟨h1.symm,h2.symm⟩

private theorem move_dist (a : Axes) (ha : a ∈ axes) (b : Bool) (x y : Word) :
    distance (move a ha b x) (move a ha b y) = distance x y := by
  cases b <;> simp [distance, digits_move, movedDigits, editDistance_map _ (back_inj a ha),
    editDistance_reverse]

private theorem move_valid (a : Axes) (ha : a ∈ axes) (b : Bool) {xs : List Word} (h : ValidCode xs) :
    ValidCode (xs.map (move a ha b)) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {x y} hxy => by simpa only [Compatible, move_dist] using hxy) h

private theorem cell_cons (w : Word) (xs : List Word) (i j : Fin 3) :
    endMatrix (w :: xs) i j = endMatrix xs i j +
      (if firstSymbol w = i ∧ lastSymbol w = j then 1 else 0) := by
  by_cases hf : firstSymbol w = i <;> by_cases hl : lastSymbol w = j <;>
    simp [endMatrix, symbolCount, symbolSection, hf, hl]

private theorem move_matrix (a : Axes) (ha : a ∈ axes) (b : Bool) (xs : List Word) :
    endMatrix (xs.map (move a ha b)) = transform (endMatrix xs) a b := by
  induction xs with
  | nil => funext i j; cases b <;> rfl
  | cons w xs ih =>
    funext i j
    have ⟨hf,hl⟩ := move_ends a ha b w
    simp only [List.map_cons, cell_cons, ih, hf, hl]
    cases b <;> simp [transform, cell_cons, back_eq, and_comm]

theorem last_cap_from_first
    (firstCap : ∀ xs : List Word, ValidCode xs → xs.length = 36 → ∀ i, symbolCount xs firstSymbol i ≤ 12)
    (xs : List Word) (hv : ValidCode xs) (hn : xs.length = 36) (i : Fin 3) :
    symbolCount xs lastSymbol i ≤ 12 := by
  let a : Axes := (0,1,2)
  have ha : a ∈ axes := by decide
  have hid : ∀ j, relabel a j = j := by decide
  have h := firstCap (xs.map (move a ha true)) (move_valid a ha true hv) (by simpa) i
  rw [← endMatrix_row, move_matrix] at h
  rw [← endMatrix_col]
  simpa only [RowSum, ColSum, transform, if_true, hid] using h

/-- Relabel any specified first-symbol section to the section labelled zero. -/
theorem realize_section_zero (xs : List Word) (hv : ValidCode xs) (s : Digit) :
    ∃ ys : List Word, ValidCode ys ∧ ys.length = xs.length ∧
      symbolCount ys firstSymbol 0 = symbolCount xs firstSymbol s := by
  have all : ∀ i : Digit, ∃ a ∈ axes, relabel a 0 = i := by decide
  obtain ⟨a,ha,e⟩ := all s
  refine ⟨xs.map (move a ha false), move_valid a ha false hv, by simp, ?_⟩
  have tst : ((fun w => firstSymbol w == 0) ∘ move a ha false) = (fun w => firstSymbol w == s) := by
    funext w
    simp only [Function.comp_apply, (move_ends a ha false w).1, Bool.false_eq_true, if_false]
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,back_eq,e]
  simp only [symbolCount,symbolSection,List.filter_map,List.length_map,tst]

/-- The finite upper-bound obligations after all proved symmetry reductions. -/
theorem upper_of_representatives
    (firstCap : ∀ xs : List Word, ValidCode xs → xs.length = 36 → ∀ i, symbolCount xs firstSymbol i ≤ 12)
    (cellCap : ∀ xs : List Word, ValidCode xs → ∀ i j, endMatrix xs i j ≤ 7)
    (empty : ∀ k, 4 ≤ k → k ≤ 7 → ∀ q ∈ representatives k,
      ¬ ∃ xs : List Word, ValidCode xs ∧ xs.length = 36 ∧ cornersOf (endMatrix xs) = q) :
    ∀ xs : List Word, ValidCode xs → xs.length ≤ 35 := by
  apply bound_iff_no36.mpr
  rintro ⟨xs, hv, hn⟩
  have hm := balanced_ends hn (firstCap xs hv hn) (last_cap_from_first firstCap xs hv hn)
  have bounds := cellCap xs hv
  have hk := matrixPeak_range hm bounds
  have e := empty _ hk.1 hk.2 _ (covers hm bounds)
  rcases representative_image (cornersOf (endMatrix xs)) with h | ⟨a,ha,b,h⟩
  · exact e ⟨xs,hv,hn,h.symm⟩
  · apply e
    refine ⟨xs.map (move a ha b), move_valid a ha b hv, by simpa, ?_⟩
    rw [move_matrix, h, recover_matrix hm]

end ProfileCensus
end EditCode
