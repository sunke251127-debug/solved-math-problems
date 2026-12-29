import Patterns.AxisFlowPivotSides

/-!
# Same-side comparison in the interior

The support of the lower row carries its positive multiplier.
The upper row and the middle row have their original counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_forward_ready (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (hn : sliceStart p s r i a ≤ n) :
    0 < (raisedRaw p s n w j a).lo * (raisedRaw p s n r i a).mid := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨h1,h2,h3,h4⟩ := F.raised_forward_range hl
  have hj := F.lt
  have hh := F.near
  apply mul_pos
  · rw [raised_lower hp hs hw]
    omega
  rw [raised_mid hp]
  omega

theorem PairFrame.raised_reverse_ready (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (hi : 2*i ≤ r) :
    0 < (raisedRaw p s n w j a).hi * (raisedRaw p s n r i a).mid := by
  have hp := F.ranges.1
  obtain ⟨h1,h2,h3,h4⟩ := F.raised_reverse_range hl
  have hh := (F.distance a).1
  apply mul_pos
  · rw [raised_upper hp]
    omega
  rw [raised_mid hp]
  omega

end Patterns.Weighted.AxisFlow
