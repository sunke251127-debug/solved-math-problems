import Patterns.AxisFlowBoxPower
import Patterns.AxisFlowTwoPieces

/-!
# The two fully occupied neighbors

Removing one dimer from the upper neighbor leaves
one ordinary tile on each side of the center product.
Their common count is a difference of two unrestricted
binomial coefficients, separated by exactly p units.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p q w s k t v i j : ℕ}

theorem free_cost {A B L S P X : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 < X) (hl : X^2*L ≤ S^2*B)
    (hu : (2+20/9*(P*(S/X))^2)*A ≤ B) :
    20*P^2*(L*A) ≤ 9*(B-A)^2 := by
  have he : 2*X^2*A+20/9*P^2*S^2*A ≤ X^2*B := by
    have ht := mul_le_mul_of_nonneg_left hu (sq_nonneg X)
    have hf : X^2*((2+20/9*(P*(S/X))^2)*A)=2*X^2*A+20/9*P^2*S^2*A := by
      field_simp
      <;> ring
    rwa [hf] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  linarith! only [mul_le_mul_of_nonneg_right he hb,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg P) ha),sq_nonneg (A*X)]

theorem full_boxes (hp : 32 ≤ p) (ht : 15*(t+p) ≤ 4*p*(s+2)) :
    20*(p:ℝ)^2*(boxes p s 0 (t+p+2)*boxes p (s+2) 0 t) ≤
      9*boxes p (s+1) 1 (t+p)^2 := by
  have hu := free_growth hp ht
  rw [Nat.cast_add,Nat.cast_ofNat] at hu
  rw [boxes_cut p (s+1) 0,if_pos (by omega : p ≤ t+p),Nat.add_sub_cancel]
  apply free_cost (boxes_nn _ _ _ _) (boxes_nn _ _ _ _) (by positivity) _ hu
  have hl := (double_trade p s 0 (t+p)).2
  rw [Nat.cast_add,Nat.cast_zero] at hl
  linarith! only [hl,
    mul_nonneg (show 0 ≤ 3*((t:ℝ)+p)+2 by positivity) (boxes_nn p s 0 (t+p+2)),
    mul_nonneg (show 0 ≤ (s:ℝ)+2 by positivity) (boxes_nn p (s+2) 0 (t+p))]

theorem full_piece (hp : 32 ≤ p) (ht : 15*(t+p) ≤ 4*p*(s+2)) (hk : k ≤ 2*(i+1)) :
    5*((k:ℝ)*p)^2*(piece p s 0 i (t+p+2)*piece p (s+2) 0 (i+1) t) ≤
      9*(piece p (s+1) 1 i (t+p)*piece p (s+1) 1 i (t+p)) := by
  have he (j : ℕ) : placements 0 j = 1 := by simp [placements]
  have hf : placements 1 i = (i:ℝ)+1 := by
    rw [placements,Nat.add_comm,Nat.choose_succ_self_right]
    push_cast
    <;> rfl
  simp only [piece,he,hf,one_mul]
  have hk' : (k:ℝ) ≤ 2*(i+1) := by exact_mod_cast hk
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2
  have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg (p:ℝ))
    (mul_nonneg (boxes_nn p s 0 (t+p+2)) (boxes_nn p (s+2) 0 t)))
  linarith! only [hh,mul_le_mul_of_nonneg_left (full_boxes hp ht) (sq_nonneg ((i:ℝ)+1))]

end Patterns.Weighted.AxisFlow
