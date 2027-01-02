import Patterns.AxisFlowTransportOrient

/-!
# Positive denominators in the two regular cases

Only the central entry of the larger hit index needs to be checked.
The other denominator in each active direction is positive by
the support inequalities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.forward_ready (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : sliceStart p s r i a ≤ n) :
    0 < (rawSlice p s n w j a).lo * (rawSlice p s n r i a).mid := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨h1,h2,h3,h4⟩ := F.forward_range hl
  have hj := F.lt
  have hh := F.near
  apply mul_pos
  · rw [raw_lower hp hs hw]
    omega
  rw [raw_mid hp]
  omega

theorem PairFrame.reverse_ready (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i ≤ r) :
    0 < (rawSlice p s n w j a).hi * (rawSlice p s n r i a).mid := by
  have hp := F.ranges.1
  obtain ⟨h1,h2,h3,h4⟩ := F.reverse_range hl
  have hh := (F.distance a).1
  apply mul_pos
  · rw [raw_upper hp]
    omega
  rw [raw_mid hp]
  omega

end Patterns.Weighted.AxisFlow
