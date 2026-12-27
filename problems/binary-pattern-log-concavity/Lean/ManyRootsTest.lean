import Patterns.ManyRootsAll

noncomputable section
open Patterns.Weighted Patterns.Weighted.ManyRoots Set

private def sample : Axis.Center :=
  ⟨false,false,8,8,64,18,by decide,by decide,by decide⟩

private theorem location : Match64 sample := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : sample.row 0 18 = 1118769038951619464 := by
  rw [location.middle le_rfl]
  norm_num

example : DimerSign.wordDet sample 100000 < 0 := by
  rw [location.determinant (by norm_num : (0:ℝ) ≤ 100000)]
  exact signs64.2.1

example :
    ∃ s ∈ Ioo (0:ℝ) 100000, ∃ t ∈ Ioo (100000:ℝ) 1000000,
    ∃ u ∈ Ioo (1000000:ℝ) 1000000000, ∃ v ∈ Ioo (1000000000:ℝ) 10000000000000,
    ∀ z : ℝ, 0 ≤ z → DimerSign.wordDet sample z = 14400*(z-s)*(z-t)*(z-u)*(z-v) :=
  location.four

private def example11 : Axis.Center :=
  ⟨false,false,3,3,26,11,by decide,by decide,by decide⟩

example : Two example11 :=
  FamilyAt.two (c:=example11) ⟨by decide,by decide,by decide⟩

example (z : ℝ) (hz : 0 ≤ z) : 0 < DimerSign.wordDet ten z :=
  ten_strict hz
