import Patterns.AxisFlowPivotEdge

/-!
# Splitting the lifted comparison into four cases

The inner tests use scaled counts. The outer tests have the
unscaled hypotheses and conclusions, including the cost on the
preceding count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_pay (F : PairFrame p k s r w i j) (n a : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    let L := raisedRaw p s n r i a
    let R := raisedRaw p s n w j a
    let aim := ScoreSlice.Pays k i j A B L R
    (L.forward R → sliceStart p s r i a ≤ n → aim) →
    (L.reverse R → 2*i ≤ r → aim) →
    (S.forward T → n < sliceStart p s r i a → ScoreSlice.Pays k i j A B S T) →
    (S.reverse T → 2*i = r+1 → ScoreSlice.Pays k i j A B S T) → aim := by
  intro S T L R aim hf hr h₁ h₂
  have hs := F.ranges.2.1
  by_cases hl : L.forward R
  · rcases le_or_gt (sliceStart p s r i a) n with hn|hn
    · exact hf hl hn
    have hm : S.mid=0 := F.raised_boundary (.inl hn)
    exact ScoreSlice.raised_edge hs hm (h₁ (ScoreSlice.raised_forward_zero hs hm hl) hn)
  by_cases hu : L.reverse R
  · rcases le_or_gt (2*i) r with hi|hi
    · exact hr hu hi
    have hm : S.mid=0 := F.raised_boundary (.inr hi)
    have he := (F.raised_reverse_range hu).1
    exact ScoreSlice.raised_edge hs hm (h₂ (ScoreSlice.raised_reverse_zero hs hm hu) (by omega))
  obtain ⟨hS,hT⟩ := F.raised a n
  exact hS.paid hT ha hb (le_of_not_gt hl) (le_of_not_gt hu)

end Patterns.Weighted.AxisFlow
