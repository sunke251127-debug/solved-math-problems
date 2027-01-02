import Patterns.AxisFlowTransportShiftCost

/-!
# Reverse interior excess after pairing bounded parts

The result applies to every pair of interior indices.
The lower and upper supports are only used to make the middle
product strictly positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.shift_cost (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let X := ((r-2*i:ℕ):ℝ)+1
    let Y := (shiftTop (r-2*i) (w-2*j):ℝ)
    (upperFactor X Y (4*((k:ℝ)+1))-1)^2 ≤
      ((i:ℝ)-j)^2*shiftPairCost k (r-2*i)*upperFactor X Y (4*((k:ℝ)+1)) := by
  intro X Y
  have hw := F.right_le
  have hu := F.near'
  have hl := F.left_le
  have hj := F.lt
  have hx : 0 < X := by unfold X; positivity
  have hy : X+1 ≤ Y := by
    unfold X Y
    exact_mod_cast (show r-2*i+1+1 ≤ shiftTop (r-2*i) (w-2*j) by unfold shiftTop; omega)
  have he : Y ≤ (k:ℝ)+1 := by
    unfold Y
    exact_mod_cast (show shiftTop (r-2*i) (w-2*j) ≤ k+1 by unfold shiftTop; omega)
  have hd : Y-X ≤ 2*((i:ℝ)-j) := by
    have h : Y+2*j ≤ X+2*i := by
      unfold X Y
      exact_mod_cast (show shiftTop (r-2*i) (w-2*j)+2*j ≤ r-2*i+1+2*i by unfold shiftTop; omega)
    linarith only [h]
  unfold shiftPairCost
  rw [show ((r-2*i:ℕ):ℝ)+2=X+1 by unfold X; ring]
  exact shift_upper_cost hx hy (by positivity) he hd

theorem PairFrame.shift_excess (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*shiftPairCost k (r-2*i))*(S.mid*T.mid) := by
  obtain ⟨hS,hT⟩ := F.raw a n
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  have hs := (raw_mid (s:=s) (n:=n) (r:=r) (i:=i) (a:=a) (by omega : 2 ≤ p)).mpr
    ⟨hr,by omega⟩
  exact hS.direct_upper hT (mul_pos hs (F.active (Or.inr hl)).2) hl
    (F.shift_upper hp hr ht hv) (F.shift_cost hr)

end Patterns.Weighted.AxisFlow
