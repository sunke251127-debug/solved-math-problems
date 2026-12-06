import Row12Leaves.P643.T000000
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P643 : Row12.ShapeExcluded 6 4 3 :=
  Or.inr (Row12.finishRanges Row12Leaves.P643.T000000 (Nat.le_refl _))
