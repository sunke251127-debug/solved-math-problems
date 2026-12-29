import Patterns.AxisFlowPivotShortCount

/-!
# Separate estimates on the two sides of the early pair

The right estimate uses all the available displacement except the
first three units. Reserving those units makes the two small binomial
comparisons on the left sufficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem short_five_left (hs : 4 ≤ s) (hi : 1 ≤ i) (hr : 2*i+1 ≤ r)
    (ht : t ≤ 1) (hn : n+2 = sliceStart 5 s r i a+t) :
    let q := ((r-2*i:ℕ):ℝ)
    (i:ℝ)*(rawSlice 5 s n r i a).lo*(9*((s:ℝ)+1)*(s+2)) ≤
      (q+2)*(s+q+2)*(s+q+3)*(1/3)*(rawSlice 5 s n r i a).prev := by
  have hp : 2 ≤ 5 := by decide
  dsimp only
  rw [raw_lo_at hp (by omega) hr hn,
    raw_prev_at hp hi (by omega : 2*i ≤ r+1)
      (by omega : n+(5-2) = sliceStart 5 s r i a+(1+t)),
    show r+2-2*i=r-2*i+2 by omega]
  have hl := mul_le_mul_of_nonneg_right (choose_back hi hr)
    (mul_nonneg (show 0 ≤ 9*((s:ℝ)+1)*(s+2) by positivity) (boxes_nn 5 (s-1) (r-2*i-1) t))
  have hh := mul_le_mul_of_nonneg_left
    (short_five_boxes hs (by omega : 1 ≤ r-2*i) ht)
    (Nat.cast_nonneg (α:=ℝ) ((r-i+1).choose (i-1)))
  linarith only [hl,hh]

theorem PairFrame.short_five_right (F : PairFrame 5 k s r w i j)
    (hl : (rawSlice 5 s n r i a).forward (rawSlice 5 s n w j a))
    (hn : n < sliceStart 5 s r i a) :
    let q := ((r-2*i:ℕ):ℝ)
    ((k:ℝ)+1)*((q+2)*(s+q+2)*(s+q+3))*(rawSlice 5 s n w j a).hi ≤
      ((i:ℝ)-j)^2*(9*((s:ℝ)+1)*(s+2))*(rawSlice 5 s n w j a).mid := by
  obtain ⟨hr,_,_,hc⟩ := F.forward_range hl
  have hij := F.lt
  have hnear := F.near
  have hs := F.free
  have hq := F.left_le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hc
  have hd : t+2 ≤ 3*(i-j) := by unfold sliceStart at ht hn; omega
  have hh := short_five_step hs (by omega : 1 ≤ w) F.right_le (by omega : 2*j ≤ w)
    (by omega : n=sliceStart 5 s w j a+(t+2)) (by omega : 1 ≤ i-j)
    (by omega : r-2*i+2*(i-j) ≤ s+1) (by omega) hd (F.score.trans hs)
  dsimp only
  rw [← Nat.cast_sub hij.le]
  apply le_trans _ hh
  have hx : (((r-2*i:ℕ):ℝ)+2) ≤ ((w-2*j:ℕ):ℝ)+1 := by
    exact_mod_cast (show r-2*i+2 ≤ w-2*j+1 by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity))
    (by positivity)) (F.raw a n).2.upper

end Patterns.Weighted.AxisFlow
