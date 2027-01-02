import Patterns.AxisFlowTransportReady

/-!
# Four cases for a pair of distinct indices

There are two interior comparisons. Only the forward comparison
can start one or two positions too soon. Only the reverse comparison
can use one more slot than the central row has.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.pay (F : PairFrame p k s r w i j) (n a : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    let aim := ScoreSlice.Pays k i j A B S T
    (S.forward T → sliceStart p s r i a ≤ n → 0 < T.lo*S.mid → aim) →
    (S.reverse T → 2*i ≤ r → 0 < T.hi*S.mid → aim) →
    (S.forward T → (sliceStart p s r i a = n+1 ∨ sliceStart p s r i a = n+2) → aim) →
    (S.reverse T → 2*i = r+1 → aim) → aim := by
  intro S T aim h1 h2 h3 h4
  by_cases hl : S.forward T
  · by_cases hn : sliceStart p s r i a ≤ n
    · exact h1 hl hn (F.forward_ready hl hn)
    have he := (F.forward_range hl).2.1
    exact h3 hl (by omega)
  by_cases hr : S.reverse T
  · by_cases hi : 2*i ≤ r
    · exact h2 hr hi (F.reverse_ready hr hi)
    have he := (F.reverse_range hr).1
    exact h4 hr (by omega)
  obtain ⟨hs,ht⟩ := F.raw a n
  exact hs.paid ht ha hb (le_of_not_gt hl) (le_of_not_gt hr)

end Patterns.Weighted.AxisFlow
