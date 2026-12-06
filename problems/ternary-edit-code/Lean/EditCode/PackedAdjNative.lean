import EditCode.PackedAdj
import EditCode.CheapConflict

namespace EditCode.PackedAdj.Native

private theorem covered : ∀ a b : Word,
    (adj a).testBit b.val = true ∨ close a b = true := by native_decide

/-- Every missing bit has an explicit witness of a distance of at most two. -/
theorem sound {a b : Word} (h : Compatible a b) : (adj a).testBit b.val = true := by
  rcases covered a b with hp | hc
  · exact hp
  · have short := close_sound hc
    rw [fastDistance_eq] at short
    exact False.elim (Nat.not_lt_of_ge h short)

end EditCode.PackedAdj.Native
