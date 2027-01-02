import Patterns.AxisFlowTransportReverseRead

/-!
# The reverse quotient with the slot count exhausted

Combine the two different positions at the lower hit index with
the exact upper value at the larger hit index. The two distances
are related by a single linear constraint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.reverse_value (F : PairFrame p k s r w i j)
    (ha : 12 ≤ A*((p:ℝ)*(p-1:ℝ)))
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i = r+1) :
    ((k:ℝ)+1)*i*((rawSlice p s n r i a).hi*(rawSlice p s n w j a).lo) ≤
      A*((i:ℝ)-j)^2*((rawSlice p s n r i a).prev*(rawSlice p s n w j a).mid) := by
  obtain ⟨t,v,ht,hv,hh⟩ := F.reverse_lengths hl
  have hj := (F.reverse_range hl).2.2.1
  have hr := F.left
  have hw := F.right_le
  have h1 := F.near'
  have h2 := F.free
  have hij := F.lt
  have hp := F.ranges.1
  have hs := F.ranges.2.1
  have he := reverse_apply F.width (F.score.trans h2) (by omega : k+1 ≤ 2*i+1)
    (by omega : i=j+(i-j)) (by omega) (by omega : 1 ≤ w-2*j)
    (by omega) (by omega) hh ha
  rw [Nat.cast_sub hij.le,show w-2*j+j=w-j by omega] at he
  obtain ⟨hx,hy⟩ := reverse_read hp hi ht
  rw [hx,hy,raw_lo_at hp hs hj (by omega : n+2=sliceStart p s w j a+(v+2)),
    raw_mid_at hp (by omega : 2*j ≤ w) hv]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)]

end Patterns.Weighted.AxisFlow
