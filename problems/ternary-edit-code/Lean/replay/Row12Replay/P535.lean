import Row12Leaves.P535.B000000_032768
import Row12Leaves.P535.T032768
import EditCode.Row12Covers
open EditCode

theorem Row12Replay.P535 : Row12.ShapeExcluded 5 3 5 :=
  Or.inr (Row12.finishRanges (Row12.join Row12Leaves.P535.B000000_032768 Row12Leaves.P535.T032768) (Nat.le_refl _))
