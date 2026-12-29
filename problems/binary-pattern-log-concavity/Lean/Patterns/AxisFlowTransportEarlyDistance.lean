import Patterns.AxisFlowTransportEarlyRight

/-!
# Cancellation between the two missing-length estimates

When the first central entry is too early, the other residual
length is at most (p−2)(i−j). At least two more available sites
on that side absorb the factor kept in the lower comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.forward_right (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : n < sliceStart p s r i a) :
    ((k:ℝ)+1)*(((r-2*i:ℕ):ℝ)+2)*(rawSlice p s n w j a).hi ≤
      ((i:ℝ)-j)^2*((p-2:ℕ):ℝ)^2*(rawSlice p s n w j a).mid := by
  obtain ⟨hr,_,_,hc⟩ := F.forward_range hl
  have hij := F.lt
  have hnear := F.near
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hc
  have hd : t+2 ≤ (i-j)*(p-2) := by
    have he : (i-j)*(p-2)+(p-2)*j=(p-2)*i := by
      rw [Nat.mul_comm (i-j),← Nat.mul_add,Nat.sub_add_cancel hij.le]
    unfold sliceStart at ht hn
    omega
  have hj : 2*j ≤ w := by omega
  have hh := score_upper_step F.ranges.1 F.free F.right_le hj ht
  have hx : (((r-2*i:ℕ):ℝ)+2) ≤ ((w-2*j:ℕ):ℝ)+1 := by
    exact_mod_cast (show r-2*i+2 ≤ w-2*j+1 by omega)
  have hy : ((t:ℝ)+1)*(t+2) ≤ ((i:ℝ)-j)^2*((p-2:ℕ):ℝ)^2 := by
    rw [← mul_pow,← Nat.cast_sub hij.le]
    exact_mod_cast (show (t+1)*(t+2) ≤ ((i-j)*(p-2))^2 by
      rw [sq]
      exact Nat.mul_le_mul (by omega) hd)
  have hs := (F.raw a n).2
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) hs.upper)
    (hh.trans (mul_le_mul_of_nonneg_right hy hs.center))

end Patterns.Weighted.AxisFlow
