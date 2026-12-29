import Patterns.AxisFlowDelayJoin

/-!
# The reverse boundary at the third slope

Twice the larger hit count exceeds the number of slots
at the middle score by one. The previous coefficient then supplies
the entire right side.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem boundary_apply (hp : 7 ≤ p) (hs : 4 ≤ s) (hl : k ≤ s)
    (hk : k+1 ≤ 2*i+1) (hd : i=j+d) (hd' : 1 ≤ d)
    (hu : 1 ≤ u) (hu' : u ≤ 2*d) (hw : u ≤ s+1) (ht : t+p ≤ v+1) :
    ((k:ℝ)+1)*(boxes p (s+1) 0 t *
      (((u+j-1).choose j:ℝ)*boxes p (s-1) (u-1) (v+2))) ≤
      4/27*(d:ℝ)^2*boxes p s 1 (t+p)*(((u+j).choose j:ℝ)*boxes p s u v) := by
  have hh := boxes_bound hp (by omega : 1 ≤ s) hu ht
  have h0 := last_budget hk hd hu' hd' hs hw hl
  have hy : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have he := SlotDelay.combine (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (choose_down hu j) hh h0
    (by norm_num : 32/3 ≤ (4:ℝ)/27*72)
  linarith only [he]

theorem value (F : PairFrame p k s r w i j)
    (hwid : 7 ≤ p)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i = r+1) :
    ((k:ℝ)+1)*i*((rawSlice p s n r i a).hi*(rawSlice p s n w j a).lo) ≤
      4/27*((i:ℝ)-j)^2*((rawSlice p s n r i a).prev*(rawSlice p s n w j a).mid) := by
  obtain ⟨t,v,ht,hv,hh⟩ := F.reverse_lengths hl
  have hj := (F.reverse_range hl).2.2.1
  have hr := F.left
  have hw := F.right_le
  have h1 := F.near'
  have h2 := F.free
  have hij := F.lt
  have hp := F.ranges.1
  have hs := F.ranges.2.1
  have he := boundary_apply hwid (F.score.trans h2) h2 (by omega : k+1 ≤ 2*i+1)
    (by omega : i=j+(i-j)) (by omega) (by omega : 1 ≤ w-2*j)
    (by omega) (by omega) hh
  rw [Nat.cast_sub hij.le,show w-2*j+j=w-j by omega] at he
  obtain ⟨hx,hy⟩ := reverse_read hp hi ht
  rw [hx,hy,raw_lo_at hp hs hj (by omega : n+2=sliceStart p s w j a+(v+2)),
    raw_mid_at hp (by omega : 2*j ≤ w) hv]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)]

theorem boundary (F : PairFrame p k s r w i j)
    (hp : 7 ≤ p)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i = r+1) :
    ScoreSlice.Pays k i j (4/27) 0 (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  have hm : (rawSlice p s n r i a).mid=0 := by
    apply le_antisymm _ hs.center
    apply le_of_not_gt
    intro hx
    have := ((raw_mid F.ranges.1).mp hx).1
    omega
  have hu : (rawSlice p s n r i a).lo=0 := by
    obtain ⟨hp,hs0,hr,_,_⟩ := F.ranges
    apply le_antisymm _ hs.lower
    apply le_of_not_gt
    intro hx
    have := ((raw_lower hp hs0 hr).mp hx).1
    omega
  rw [ScoreSlice.Pays,ScoreSlice.excess,hm,hu]
  linarith only [mul_le_mul_of_nonneg_left (SlotDelay.value F hp hl hi)
    (show 0 ≤ (k:ℝ)+1 by positivity)]

end SlotDelay

end Patterns.Weighted.AxisFlow
