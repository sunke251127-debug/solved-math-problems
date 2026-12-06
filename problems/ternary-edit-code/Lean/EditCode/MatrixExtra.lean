import EditCode.MatrixBits

namespace EditCode.MatrixBits.Native

def extraCases : List Corners := [⟨1,5,6,1⟩,⟨1,5,5,2⟩,⟨1,5,6,2⟩]

private theorem checked : extraCases.all (fun p => !test p.matrix) = true := by native_decide

theorem extra_excluded {p : Corners} (hp : p ∈ extraCases) {xs : List Word} (hc : ValidCode xs) :
    endMatrix xs ≠ p.matrix := by
  have h := List.all_eq_true.mp checked p hp
  exact excludes (by simpa using h) hc

end EditCode.MatrixBits.Native
