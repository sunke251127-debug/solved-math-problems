import Patterns.AxisFlowPivotRate

/-!
# A scaled inequality for the two length counts

Subtract the mandatory positions in each row. The rightmost
positive count provides both nonnegative slacks. The earlier
one is larger by at least one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem walk_gain (hp : 1 ≤ p) (hq : q ≤ w) (hs : q ≤ s+1) (a n : ℕ) :
    ((s:ℝ)+2)*(Space.walk p s n q a * Space.walk p (s+2) n (w+1) a) ≤
      ((s:ℝ)+1)*(Space.walk p (s+1) n (q+1) a * Space.walk p (s+1) n w a) := by
  rcases lt_or_ge n (a+(s+2)+(w+1)) with h|h
  · rw [Space.below h p,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Space.walk_nn _ _ _ _ _) (Space.walk_nn _ _ _ _ _))
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : a+(s+1)+(q+1) ≤ n)
  have he := score_rate_gain hp (by omega : 1 ≤ s+1) hs hq (by omega : v ≤ t)
  rw [scoreRate,scoreRate,Nat.add_sub_cancel,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)] at he
  push_cast at he
  rw [walk_boxes p (by omega : n=a+s+q+(t+2)),walk_boxes p hv,walk_boxes p ht,
    walk_boxes p (by omega : n=a+(s+1)+w+(v+2))]
  linarith only [he]

theorem core_gain (hp : 1 ≤ p) (hr : r ≤ w) (hs : r ≤ s+1) (n i a : ℕ) :
    ((s:ℝ)+2)*(Space.core p s n r i a * Space.core p (s+2) n (w+1) i a) ≤
      ((s:ℝ)+1)*(Space.core p (s+1) n (r+1) i a * Space.core p (s+1) n w i a) := by
  rcases lt_or_ge r (2*i) with hi|hi
  · rw [Space.over hi,zero_mul,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _))
  unfold Space.core
  rw [show w+1-i=w-i+1 by omega,show r+1-i=r-i+1 by omega,
    show w+1-2*i=w-2*i+1 by omega,show r+1-2*i=r-2*i+1 by omega,
    mul_mul_mul_comm (↑((r-i).choose i):ℝ),mul_mul_mul_comm (↑((r-i+1).choose i):ℝ),
    mul_left_comm ((s:ℝ)+2),mul_left_comm ((s:ℝ)+1)]
  exact mul_le_mul (choose_outer (by omega : i ≤ r-i) (by omega : r-i ≤ w-i))
    (walk_gain hp (by omega : r-2*i ≤ w-2*i) (by omega : r-2*i ≤ s+1) _ n)
    (mul_nonneg (by positivity) (mul_nonneg (Space.walk_nn _ _ _ _ _) (Space.walk_nn _ _ _ _ _)))
    (by positivity)

end Patterns.Weighted.AxisFlow
