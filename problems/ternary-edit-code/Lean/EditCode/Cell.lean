import EditCode.Reduction
import EditCode.Four
import EditCode.PrefixDistance
import EditCode.Isometry

namespace EditCode

/-- The four base-three digits left by deleting the first and last digits. -/
def middleIndex (w : Word) : Four.Vertex := ⟨w.val / 3 % 81, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem split_digits : ∀ w : Word,
    digits w = firstSymbol w :: (Four.digits (middleIndex w) ++ [lastSymbol w]) := by decide

theorem editDistance_cancel_suffix (xs ys : List Digit) (a : Digit) :
    editDistance (xs ++ [a]) (ys ++ [a]) = editDistance xs ys := by
  rw [← editDistance_reverse (xs ++ [a]) (ys ++ [a])]
  simp [List.reverse_append, editDistance_cancel_prefix, editDistance_reverse]

theorem middle_compatible {x y : Word} (hf : firstSymbol x = firstSymbol y)
    (hl : lastSymbol x = lastSymbol y) (h : Compatible x y) :
    3 ≤ editDistance (Four.digits (middleIndex x)) (Four.digits (middleIndex y)) := by
  change 3 ≤ editDistance (digits x) (digits y) at h
  simpa only [split_digits x, split_digits y, hf, hl, editDistance_cancel_prefix,
    editDistance_cancel_suffix] using h

/-- An unconditional bound for each of the nine cells, from the four-digit theorem. -/
theorem endMatrix_le_seven (xs : List Word) (hc : ValidCode xs) (i j : Fin 3) :
    endMatrix xs i j ≤ 7 := by
  let cell := symbolSection (symbolSection xs firstSymbol i) lastSymbol j
  have valid : ValidCode cell :=
    hc.sublist ((List.filter_sublist ..).trans (List.filter_sublist ..))
  have tags : ∀ w ∈ cell, firstSymbol w = i ∧ lastSymbol w = j := by
    intro w hw
    simp only [cell, symbolSection, List.mem_filter, beq_iff_eq] at hw
    exact ⟨hw.1.2, hw.2⟩
  have hm : (cell.map middleIndex).Pairwise (fun a b => 3 ≤ editDistance (Four.digits a) (Four.digits b)) := by
    apply List.pairwise_map.mpr
    apply valid.imp_of_mem
    intro a b ha hb hab
    exact middle_compatible ((tags a ha).1.trans (tags b hb).1.symm)
      ((tags a ha).2.trans (tags b hb).2.symm) hab
  have bound := Four.upper (cell.map middleIndex) hm
  simpa only [List.length_map] using bound

/-- Unconditional six-digit bound furnished by all nine four-digit cells. -/
theorem code_le_sixty_three (xs : List Word) (hc : ValidCode xs) : xs.length ≤ 63 := by
  have hr (i : Fin 3) : symbolCount xs firstSymbol i ≤ 21 := by
    have row := endMatrix_row xs i
    dsimp [RowSum] at row
    have b0 := endMatrix_le_seven xs hc i 0
    have b1 := endMatrix_le_seven xs hc i 1
    have b2 := endMatrix_le_seven xs hc i 2
    omega
  have total := symbolCount_sum xs firstSymbol
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  omega

end EditCode
