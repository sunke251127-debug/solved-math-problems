import Row12FastLeaves.P454.B000000_131072
import Row12FastLeaves.P454.T131072
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P454 : Row12.ShapeExcluded 4 5 4 :=
  Or.inr (Row12.finishRanges (Row12.join Row12FastLeaves.P454.B000000_131072 Row12FastLeaves.P454.T131072) (Nat.le_refl _))
