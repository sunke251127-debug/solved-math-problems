import Row12Leaves.P553.T000000
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P553 : Row12.ShapeExcluded 5 5 3 :=
  Or.inr (Row12.finishRanges Row12Leaves.P553.T000000 (Nat.le_refl _))
