import Row12Leaves.P463.T000000
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P463 : Row12.ShapeExcluded 4 6 3 :=
  Or.inr (Row12.finishRanges Row12Leaves.P463.T000000 (Nat.le_refl _))
