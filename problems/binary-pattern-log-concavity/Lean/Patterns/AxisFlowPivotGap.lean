import Patterns.AxisFlowPivotLift

/-!
# A positive term in the gap from a scaled pair comparison

Apply the variance estimate to a scaled left row and undo
the factor after summation. The new constant depends only on
the free order and the central score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def LiftPairs (c : Center) (A B : ℝ) : Prop :=
  HitPairs c.k (scoreLift (orderAt c)*A) B
    (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1))

theorem LiftPairs.det (h : LiftPairs c A B) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) :
    ((c.k:ℝ)+1)*(scoreLift (orderAt c)*c.row z (c.k-1)*c.row z (c.k+1)-c.row z c.k^2) ≤
      scoreLift (orderAt c)*(A*z+B/4)*c.row z c.k^2 := by
  obtain ⟨hl,hs,_⟩ := slot_range c
  have hk := c.hk
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have ht : ∀ i, slotsAt c < i → hitCoeff c c.k i=0 := by
    intro i hi
    unfold slotsAt at hi
    exact hit_zero (by omega)
  have hu := (score_lift_pos (lift_order_pos c)).le
  unfold LiftPairs at h
  have hh := h.loss (mul_nonneg hu ha) hb hz (all_hit_ulc c)
    (by omega) (by unfold slotsAt; omega) (hit_nn c c.k) ht (N:=c.k+2) (by unfold slotsAt; omega)
  dsimp only at hh
  rw [lift_row (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k+1) (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k) (c:=c) (N:=c.k+2) hz (by omega)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (score_lift_le (lift_order_pos c))
    (mul_nonneg hb (sq_nonneg (c.row z c.k)))]

theorem score_lift_constant (hs : 1 ≤ s) (k : ℕ) :
    scoreLift s*(((k:ℝ)+1)/(s+1:ℝ)) = (scoreLift s-1)*((k:ℝ)+1) := by
  have ht : 0 < s := by omega
  unfold scoreLift
  field_simp <;> ring

theorem LiftPairs.gap (h : LiftPairs c A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-(A*z+B/4) ≤ c.gap z := by
  have hs := lift_order_pos c
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [Center.gap,mul_assoc,sub_mul 1,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_left _ (score_lift_pos hs)
  linarith only [h.det ha hb hz,
    congrArg (fun u : ℝ => u*c.row z c.k^2) (score_lift_constant hs c.k)]

end Patterns.Weighted.AxisFlow
