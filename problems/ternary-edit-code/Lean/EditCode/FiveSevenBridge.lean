import EditCode.FiveBridge
import EditCode.FiveKernelSeven

namespace EditCode.Five.Kernel

/-- Seven words in one cell would leave at most eleven words in its full column. -/
theorem balanced_cell_le_six {xs : List Word} (hc : ValidCode xs)
    (hm : Balanced (endMatrix xs)) (i j : Digit) : endMatrix xs i j ≤ 6 := by
  apply Nat.le_of_not_gt
  intro h
  have hseven : 7 ≤ ((colProjection xs j).filter (fun v => first v == i)).length := by
    rw [projected_first_count]; omega
  have short := length_le_eleven_of_seven (colProjection_valid hc j) hseven
  have margin := (endMatrix_col xs j).symm.trans (hm.2 j)
  simp only [colProjection, List.length_map] at short
  change (symbolSection xs lastSymbol j).length = 12 at margin
  omega

end EditCode.Five.Kernel
