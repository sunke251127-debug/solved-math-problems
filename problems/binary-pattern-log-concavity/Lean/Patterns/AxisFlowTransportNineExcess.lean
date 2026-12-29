import Patterns.AxisFlowTransportNineCost

/-!
# Combining the branches for a pair at width nine

Use the comparison after the two-slot shift. For short words
the lower factors depend on both indices in the pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.nine_excess (F : PairFrame 9 k s r w i j)
    (hl : (rawSlice 9 s n r i a).forward (rawSlice 9 s n w j a))
    (ht : n=sliceStart 9 s r i a+t) :
    let S := rawSlice 9 s n r i a
    let T := rawSlice 9 s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*fullCost 9 k s (r-2*i) t (8/9))*(S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.forward_range hl
  have hj := F.lt
  have hs := F.free
  have h₁ := F.left_le
  have h₂ := F.right_le
  have h₃ := F.near
  have hq : 1 ≤ r-2*i := by omega
  have hk : r-2*i+1 ≤ k := by omega
  have hd : 1 ≤ i-j := by omega
  by_cases hw : 40 ≤ t ∨ 9*(i-j)+3 ≤ t
  · exact F.direct_excess (by decide) hl ht (nine_length F.score hs hq hk hd hw)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart 9 s w j a+(v+2) := by omega
  have he : v+1 ≤ t+7*(i-j) := (F.direct_range (by decide) ht hv').2.1
  obtain ⟨hS,hT⟩ := F.raw a n
  dsimp only
  rw [← Nat.cast_sub hj.le]
  exact hS.subtract_middle hT (F.direct_middle hl ht) hl (F.direct_transfer hr ht hv'
    (nine_short_rate F.score hs hq hk hd (by omega) (by omega) (by omega)
      (by omega) (by omega) he))

theorem PairFrame.nine_pay (F : PairFrame 9 k s r w i j)
    (hl : (rawSlice 9 s n r i a).forward (rawSlice 9 s n w j a))
    (ht : n=sliceStart 9 s r i a+t) :
    ScoreSlice.Pays k i j (8/9) 0 (rawSlice 9 s n r i a) (rawSlice 9 s n w j a) := by
  have hr := (F.forward_range hl).1
  have hi : 1 ≤ i := F.ranges.2.2.2.2
  have he := head_budget (by decide : 1 ≤ 9) hi (by norm_num : (0:ℝ) ≤ 8/9) k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at he
  exact ScoreSlice.of_excess (F.raw a n).2 (F.nine_excess hl ht)
    (budget_allows (by decide) hi (by omega) ht he)

end Patterns.Weighted.AxisFlow
