import Row12FastLeaves.P544.B000000_131072
import Row12FastLeaves.P544.T131072
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P544 : Row12.ShapeExcluded 5 4 4 :=
  Or.inr (Row12.finishRanges (Row12.join Row12FastLeaves.P544.B000000_131072 Row12FastLeaves.P544.T131072) (Nat.le_refl _))
