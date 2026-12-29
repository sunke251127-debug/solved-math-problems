import Patterns.AxisFlowSixEdgeJoin

/-!
# The reverse boundary at width six

Only the upper times lower product survives when the larger
index lies just beyond the middle support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem value (F : PairFrame 6 k s r w i j)
    (hl : (rawSlice 6 s n r i a).reverse (rawSlice 6 s n w j a))
    (hi : 2*i = r+1) :
    ((k:ℝ)+1)*i*((rawSlice 6 s n r i a).hi*(rawSlice 6 s n w j a).lo) ≤
      SlotDelay.charge k j*((i:ℝ)-j)^2*((rawSlice 6 s n r i a).prev*(rawSlice 6 s n w j a).mid) := by
  obtain ⟨t,v,ht,hv,hh⟩ := F.reverse_lengths hl
  have hj := (F.reverse_range hl).2.2.1
  have hu := F.left_le
  have hr := F.left
  have hw := F.right_le
  have h1 := F.near'
  have h2 := F.free
  have hij := F.lt
  have hp := F.ranges.1
  have hs := F.ranges.2.1
  have he := boundary_apply F.score h2 (by omega : 1 ≤ i-j) (by omega : j ≤ k+1)
    (by omega) (by omega) (by omega : 1 ≤ w-2*j) (by omega) hh
  rw [Nat.cast_sub hij.le,show w-2*j+j=w-j by omega] at he
  obtain ⟨hx,hy⟩ := reverse_read hp hi ht
  rw [hx,hy,raw_lo_at hp hs hj (by omega : n+2=sliceStart 6 s w j a+(v+2)),
    raw_mid_at hp (by omega : 2*j ≤ w) hv]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)]

theorem boundary (F : PairFrame 6 k s r w i j)
    (hl : (rawSlice 6 s n r i a).reverse (rawSlice 6 s n w j a))
    (hi : 2*i = r+1) :
    ScoreSlice.Pays k i j (SlotDelay.charge k j) 0 (rawSlice 6 s n r i a) (rawSlice 6 s n w j a) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  have hm : (rawSlice 6 s n r i a).mid=0 := by
    apply le_antisymm _ hs.center
    apply le_of_not_gt
    intro hx
    have := ((raw_mid F.ranges.1).mp hx).1
    omega
  have hu : (rawSlice 6 s n r i a).lo=0 := by
    obtain ⟨hp,hs0,hr,_,_⟩ := F.ranges
    apply le_antisymm _ hs.lower
    apply le_of_not_gt
    intro hx
    have := ((raw_lower hp hs0 hr).mp hx).1
    omega
  rw [ScoreSlice.Pays,ScoreSlice.excess,hm,hu]
  linarith only [mul_le_mul_of_nonneg_left (value F hl hi)
    (show 0 ≤ (k:ℝ)+1 by positivity)]

end SixEdge

end Patterns.Weighted.AxisFlow
