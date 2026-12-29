import Patterns.AxisFlowTransportEarlyDistance

/-!
# The full forward edge without a finite score table

At either missing length both central and upper entries of the
first column vanish. The two one-sided estimates now multiply
directly, and their factor q+2 cancels.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem forward_cancel {S T : ScoreSlice} (hs : S.Sound) (ht : T.Sound)
    (hm : S.mid=0) (hh : S.hi=0) (hy : 0 < y)
    (hl : (i:ℝ)*S.lo*x ≤ y*A*S.prev)
    (hr : ((k:ℝ)+1)*y*T.hi ≤ ((i:ℝ)-j)^2*x*T.mid) :
    ScoreSlice.Pays k i j A B S T := by
  rw [ScoreSlice.Pays,ScoreSlice.excess,hm,hh]
  apply le_of_mul_le_mul_left _ hy
  have h1 := hs.lower
  have h2 := ht.center
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((k:ℝ)+1)*((i:ℝ)-j)^2*T.mid by positivity),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ ((k:ℝ)+1)*i*S.lo by positivity)]

theorem PairFrame.forward_edge (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (he : EdgeRate p A)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : n < sliceStart p s r i a) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hr,hu,_,_⟩ := F.forward_range hl
  obtain ⟨S,T⟩ := F.raw a n
  have hm : (rawSlice p s n r i a).mid = 0 := by
    apply le_antisymm _ S.center
    exact le_of_not_gt fun hh => hn.not_ge ((raw_mid F.ranges.1).mp hh).2
  have hh : (rawSlice p s n r i a).hi = 0 := by
    apply le_antisymm _ S.upper
    apply le_of_not_gt
    intro hx
    have := ((raw_upper F.ranges.1).mp hx).2
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  have hi := F.ranges.2.2.2.2
  exact forward_cancel S T hm hh (show 0 < ((r-2*i:ℕ):ℝ)+2 by positivity)
    (forward_left hp (F.score.trans F.free) hi hr (by omega : t ≤ 1) ht ha he)
    (F.forward_right hl hn)

end Patterns.Weighted.AxisFlow
