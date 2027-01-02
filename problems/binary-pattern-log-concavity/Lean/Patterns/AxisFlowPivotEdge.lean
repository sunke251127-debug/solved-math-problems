import Patterns.AxisFlowPivotInterior

/-!
# Returning to unscaled counts at a support boundary

When the middle coefficient vanishes, the whole inequality is
homogeneous in the lift. The two boundary estimates can therefore
be used with their original costs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

variable {S T : ScoreSlice}

theorem ScoreSlice.raised_forward_zero (hs : 1 ≤ s) (hm : S.mid=0)
    (h : (S.raised s).forward (T.raised s)) : S.forward T := by
  simp only [ScoreSlice.forward,ScoreSlice.raised,hm,zero_mul] at h ⊢
  rw [mul_assoc] at h
  exact pos_of_mul_pos_right h (score_lift_pos hs).le

theorem ScoreSlice.raised_reverse_zero (hs : 1 ≤ s) (hm : S.mid=0)
    (h : (S.raised s).reverse (T.raised s)) : S.reverse T := by
  simp only [ScoreSlice.reverse,ScoreSlice.raised,hm,zero_mul] at h ⊢
  rw [mul_left_comm] at h
  exact pos_of_mul_pos_right h (score_lift_pos hs).le

theorem ScoreSlice.raised_edge (hs : 1 ≤ s) (hm : S.mid=0)
    (h : ScoreSlice.Pays k i j A B S T) :
    ScoreSlice.Pays k i j A B (S.raised s) (T.raised s) := by
  simp only [ScoreSlice.Pays,ScoreSlice.excess,ScoreSlice.raised,hm] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (score_lift_pos hs).le]

theorem PairFrame.raised_boundary (F : PairFrame p k s r w i j)
    (hh : n < sliceStart p s r i a ∨ r < 2*i) :
    (rawSlice p s n r i a).mid=0 := by
  apply le_antisymm _ (F.raw a n).1.center
  apply le_of_not_gt
  intro hi
  have he := (raw_mid F.ranges.1).mp hi
  omega

end Patterns.Weighted.AxisFlow
