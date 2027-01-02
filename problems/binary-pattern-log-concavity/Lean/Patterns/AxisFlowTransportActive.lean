import Patterns.AxisFlowTransportDistance

/-!
# The central and previous counts required by a positive excess

A strict excess in either direction forces a positive central
entry at the smaller index and a positive preceding entry at the
larger index. The larger central entry can still be zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def ScoreSlice.forward (S T : ScoreSlice) := S.mid*T.mid < S.lo*T.hi

def ScoreSlice.reverse (S T : ScoreSlice) := S.mid*T.mid < S.hi*T.lo

theorem PairFrame.forward_range (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a)) :
    2*i+1 ≤ r ∧ sliceStart p s r i a ≤ n+2 ∧
      2*j ≤ w+1 ∧ sliceStart p s w j a+2 ≤ n := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨hx,hy⟩ := F.raw a n
  unfold ScoreSlice.forward at hl
  have hh := (mul_nonneg hx.center hy.center).trans_lt hl
  exact ⟨((raw_lower hp hs hr).mp (pos_of_mul_pos_left hh hy.upper)).1,
    ((raw_lower hp hs hr).mp (pos_of_mul_pos_left hh hy.upper)).2,
    (raw_upper hp).mp (pos_of_mul_pos_right hh hx.lower)⟩

theorem PairFrame.reverse_range (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a)) :
    2*i ≤ r+1 ∧ sliceStart p s r i a+2 ≤ n ∧
      2*j+1 ≤ w ∧ sliceStart p s w j a ≤ n+2 := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  obtain ⟨hx,hy⟩ := F.raw a n
  unfold ScoreSlice.reverse at hl
  have hh := (mul_nonneg hx.center hy.center).trans_lt hl
  exact ⟨((raw_upper hp).mp (pos_of_mul_pos_left hh hy.lower)).1,
    ((raw_upper hp).mp (pos_of_mul_pos_left hh hy.lower)).2,
    (raw_lower hp hs hw).mp (pos_of_mul_pos_right hh hx.upper)⟩

theorem PairFrame.active (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a) ∨
          (rawSlice p s n r i a).reverse (rawSlice p s n w j a)) :
    0 < (rawSlice p s n r i a).prev ∧ 0 < (rawSlice p s n w j a).mid := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  have hw := F.width
  have hn := (F.distance a).1
  have ha := F.near
  have hj := F.lt
  rw [raw_prev hp hi,raw_mid hp]
  rcases hl with hl|hl
  · have he := F.forward_range hl
    omega
  have he := F.reverse_range hl
  omega

end Patterns.Weighted.AxisFlow
