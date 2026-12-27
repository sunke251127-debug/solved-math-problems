import Patterns.AxisFlowBoxRatio

/-!
# Comparing two increases of the slack

The left side uses the upper growth estimate, the
right side the lower one. A cost of zero is allowed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p s r q w t v d i j : ℕ} {x E : ℝ}

theorem boxes_relative (p w : ℕ) (hx : 0 ≤ x)
    (h : ((s:ℝ)+q)*(v+1) ≤ ((t:ℝ)+1)*r + x*(t+1)*(v+1)) :
    boxes p s q (t+1)*boxes p r w v ≤
    (1+x)*(boxes p s q t*boxes p r w (v+1)) := by
  have hu := boxes_top p s q t
  have hl := boxes_bottom p r w v
  have ha := boxes_nn p s q t
  have hb := boxes_nn p r w v
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+1)*(v+1) by positivity)
  have he := mul_le_mul_of_nonneg_right h (mul_nonneg ha hb)
  have hf := mul_le_mul_of_nonneg_right hu (mul_nonneg (show 0 ≤ (v:ℝ)+1 by positivity) hb)
  have hg := mul_le_mul_of_nonneg_left hl (mul_nonneg (show 0 ≤ (t:ℝ)+1 by positivity) ha)
  linarith only [he,hf,hg,mul_le_mul_of_nonneg_left hg hx,
    mul_nonneg (show 0 ≤ x*((t:ℝ)+1)*r by positivity) (mul_nonneg ha hb)]

theorem boxes_compare (hp : 1 ≤ p) (w : ℕ) (hx : 0 ≤ x)
    (h : ∀ a : ℕ, a < d → ((s:ℝ)+q)*(v+a+1) ≤
      ((t:ℝ)+a+1)*r + x*(t+a+1)*(v+a+1)) :
    boxes p s q (t+d)*boxes p r w v ≤
    (1+x)^d*(boxes p s q t*boxes p r w (v+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm := boxes_relative (s:=s) (r:=r) (q:=q) (t:=t+d) (v:=v+d) p w hx
      (by rw [Nat.cast_add,Nat.cast_add]; exact h d (by omega))
    have hi := ih fun a ha => h a (by omega)
    have ht := mul_le_mul hm hi
      (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
      (mul_nonneg (by positivity) (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)))
    apply le_of_mul_le_mul_right _ (mul_pos (boxes_pos hp s q (t+d)) (boxes_pos hp r w (v+d)))
    rw [pow_succ,show t+(d+1)=t+d+1 by omega,show v+(d+1)=v+d+1 by omega]
    linarith only [ht]

end Patterns.Weighted.AxisFlow
