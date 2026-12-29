import Patterns.AxisFlowTransportReverseEdge

/-!
# The two edge cases leave only positive central entries

For widths at least five the single rate condition covers both
support exceptions. The interior comparison needs only a strict
excess, the indicated positive denominator and the geometric
condition for the corresponding direction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.interior (F : PairFrame p k s r w i j) (n a : ℕ)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate p A) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    let aim := ScoreSlice.Pays k i j A B S T
    (S.forward T → sliceStart p s r i a ≤ n → 0 < T.lo*S.mid → aim) →
    (S.reverse T → 2*i ≤ r → 0 < T.hi*S.mid → aim) → aim := by
  intro S T aim hf hr
  apply F.pay n a ha hb hf hr
  · intro hl hn
    exact F.forward_edge hp ha he hl (by omega)
  intro hl hi
  exact F.reverse_edge (he.reverse F.width ha) hl hi

end Patterns.Weighted.AxisFlow
