import Patterns.AxisFlowPivotSupport

/-!
# Lengths needed by a scaled cross product

The larger of the two cross products specifies which neighboring
coefficients must be positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_forward_range (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a)) :
    2*i+1 ≤ r ∧ sliceStart p s r i a ≤ n+2 ∧
      2*j ≤ w+1 ∧ sliceStart p s w j a+2 ≤ n := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨hx,hy⟩ := F.raised a n
  unfold ScoreSlice.forward at hl
  have hh := (mul_nonneg hx.center hy.center).trans_lt hl
  exact ⟨((raised_lower hp hs hr).mp (pos_of_mul_pos_left hh hy.upper)).1,
    ((raised_lower hp hs hr).mp (pos_of_mul_pos_left hh hy.upper)).2,
    (raised_upper hp).mp (pos_of_mul_pos_right hh hx.lower)⟩

theorem PairFrame.raised_reverse_range (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    2*i ≤ r+1 ∧ sliceStart p s r i a+2 ≤ n ∧
      2*j+1 ≤ w ∧ sliceStart p s w j a ≤ n+2 := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨hx,hy⟩ := F.raised a n
  unfold ScoreSlice.reverse at hl
  have hh := (mul_nonneg hx.center hy.center).trans_lt hl
  exact ⟨((raised_upper hp).mp (pos_of_mul_pos_left hh hy.lower)).1,
    ((raised_upper hp).mp (pos_of_mul_pos_left hh hy.lower)).2,
    (raised_lower hp hs hw).mp (pos_of_mul_pos_right hh hx.upper)⟩

end Patterns.Weighted.AxisFlow
