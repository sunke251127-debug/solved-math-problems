import Patterns.AxisFlowTransportSides

/-!
# The support separation of two different hit counts

After cutting the two boundaries the slot counts differ by at
most one. This controls the change of the starting length between
the two columns, including adjacent hits at width four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.ranges (F : PairFrame p k s r w i j) :
    2 ≤ p ∧ 1 ≤ s ∧ 1 ≤ r ∧ 1 ≤ w ∧ 1 ≤ i := by
  have hp := F.width
  have hk := F.score
  have hs := F.free
  have hr := F.left
  have hw := F.right
  have hi := F.lt
  omega

theorem PairFrame.distance (F : PairFrame p k s r w i j) (a : ℕ) :
    sliceStart p s w j a < sliceStart p s r i a ∧
      sliceStart p s r i a ≤ sliceStart p s w j a + (p-1)*(i-j) := by
  have hp := F.width
  have hij := F.lt
  have hr := F.near
  have hw := F.near'
  have he : (p-2)*(i-j)+(p-2)*j=(p-2)*i := by rw [← Nat.mul_add,Nat.sub_add_cancel hij.le]
  have hl : 2 ≤ (p-2)*(i-j) := by
    have hh := Nat.mul_le_mul (show 2 ≤ p-2 by omega) (show 1 ≤ i-j by omega)
    omega
  have hu : (p-1)*(i-j) = (p-2)*(i-j)+(i-j) := by
    rw [show p-1=p-2+1 by omega,Nat.add_mul,one_mul]
  unfold sliceStart
  omega

theorem PairFrame.raw (F : PairFrame p k s r w i j) (a n : ℕ) :
    (rawSlice p s n r i a).Sound ∧ (rawSlice p s n w j a).Sound := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  exact ⟨raw_sound (by omega) hs hr _ _ _,raw_sound (by omega) hs hw _ _ _⟩

end Patterns.Weighted.AxisFlow
