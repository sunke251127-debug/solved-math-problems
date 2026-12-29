import Patterns.AxisFlowSixEdgeBoundary

/-!
# Both endpoints at width six

The same charge works for the two support boundaries.
The interior reverse estimate uses this charge too.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem ends (F : PairFrame 6 k s r w i j) (n a : ℕ) :
    let S := rawSlice 6 s n r i a
    let T := rawSlice 6 s n w j a
    (S.forward T → n < sliceStart 6 s r i a → ScoreSlice.Pays k i j (SlotDelay.charge k j) 0 S T) ∧
      (S.reverse T → 2*i = r+1 → ScoreSlice.Pays k i j (SlotDelay.charge k j) 0 S T) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  exact ⟨fun h hh => SlotDelay.raise_price hs ht (short_edge F h hh),fun h hi => boundary F h hi⟩

end SixEdge

end Patterns.Weighted.AxisFlow
