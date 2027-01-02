import Patterns.AxisFlowTransportMoveRate

/-!
# A square bound with a cost independent of the pair

The exact distortion for d moves is at most d squared times
the distortion for one move. All lengths and positive counts
are covered simultaneously.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem move_square (hp : 2 ≤ p) (hd : 1 ≤ d) (t : ℕ) :
    (moveFactor t (((p:ℝ)-2)*d)-1)^2 ≤
      ((d:ℝ)^2*moveCost t ((p:ℝ)-2))*moveFactor t (((p:ℝ)-2)*d) := by
  have hx := Nat.cast_nonneg (α:=ℝ) t
  have hy : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hz : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn := mul_nonneg hy (Nat.cast_nonneg (α:=ℝ) d)
  rw [move_factor_square hx hn]
  exact mul_le_mul_of_nonneg_right (move_scale hx hy hz) (move_factor_pos hx hn).le

theorem PairFrame.move_excess (F : PairFrame p k s r w i j) (hp : 5 ≤ p) (hu : p ≤ 8)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*moveCost t ((p:ℝ)-2))*(S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart p s w j a+(v+2) := by omega
  have he := (F.direct_range hp ht hv').2.1
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have h₁ : r-2*i-1+2*(i-j) ≤ s := by omega
  have h₂ : r-2*i-1+2*(i-j) ≤ w-2*j+1 := by omega
  have h₃ : v ≤ t+(p-2)*(i-j) := by omega
  obtain ⟨hS,hT⟩ := F.raw a n
  dsimp only
  rw [← Nat.cast_sub hj.le]
  exact hS.direct_lower hT (F.direct_middle hl ht) hl
    (F.direct_transfer hr ht hv' (score_rate_move_factor hp hu (F.score.trans hk) h₁ h₂ h₃))
    (move_square (by omega) (by omega) t)

end Patterns.Weighted.AxisFlow
