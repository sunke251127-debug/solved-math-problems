import Patterns.AxisFlowPivotShortSides

/-!
# Both endpoint comparisons for width five

The two early forward positions and the final reverse slot both use
the constant one third. No ultralogconcavity correction is necessary
at these endpoints.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.short_five_edge (F : PairFrame 5 k s r w i j)
    (hl : (rawSlice 5 s n r i a).forward (rawSlice 5 s n w j a))
    (hn : n < sliceStart 5 s r i a) :
    ScoreSlice.Pays k i j (1/3) 0 (rawSlice 5 s n r i a) (rawSlice 5 s n w j a) := by
  obtain ⟨hr,hu,_,_⟩ := F.forward_range hl
  obtain ⟨S,T⟩ := F.raw a n
  have hm : (rawSlice 5 s n r i a).mid = 0 := by
    apply le_antisymm _ S.center
    exact le_of_not_gt fun hh => hn.not_ge ((raw_mid F.ranges.1).mp hh).2
  have hh : (rawSlice 5 s n r i a).hi = 0 := by
    apply le_antisymm _ S.upper
    apply le_of_not_gt
    intro hx
    have := ((raw_upper F.ranges.1).mp hx).2
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  have hi := F.ranges.2.2.2.2
  let q := ((r-2*i:ℕ):ℝ)
  have hx : 0 ≤ q := by unfold q; positivity
  exact forward_cancel S T hm hh (show 0 < (q+2)*(s+q+2)*(s+q+3) by positivity)
    (short_five_left (F.score.trans F.free) hi hr (by omega : t ≤ 1) ht)
    (F.short_five_right hl hn)

theorem PairFrame.five_ends (F : PairFrame 5 k s r w i j) (n a : ℕ) :
    let S := rawSlice 5 s n r i a
    let T := rawSlice 5 s n w j a
    (S.forward T → n < sliceStart 5 s r i a → ScoreSlice.Pays k i j (1/3) 0 S T) ∧
      (S.reverse T → 2*i = r+1 → ScoreSlice.Pays k i j (1/3) 0 S T) :=
  ⟨fun h hn => F.short_five_edge h hn,fun h hi => F.fifth_edge (by decide) h hi⟩

end Patterns.Weighted.AxisFlow
