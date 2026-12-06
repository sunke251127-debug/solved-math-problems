import EditCode.MatrixSearch

namespace EditCode.MatrixSearch.Native

/-- A closed maximal-cell-six family; evaluation uses Lean's native decision procedure. -/
private theorem checked :
    (List.range 7).all (fun d => !profileTest (Corners.mk 0 6 6 d).matrix) = true := by
  native_decide

theorem no_six_six {d : Nat} (hd : d < 7) {c : List Word} (hc : ValidCode c) :
    endMatrix c ≠ (Corners.mk 0 6 6 d).matrix := by
  have h := List.all_eq_true.mp checked d (List.mem_range.mpr hd)
  apply excludes _ hc
  simpa using h

end EditCode.MatrixSearch.Native
