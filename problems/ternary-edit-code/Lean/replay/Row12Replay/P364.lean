import Row12Leaves.P364.T000000
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P364 : Row12.ShapeExcluded 3 6 4 :=
  Or.inr (Row12.finishRanges Row12Leaves.P364.T000000 (Nat.le_refl _))
