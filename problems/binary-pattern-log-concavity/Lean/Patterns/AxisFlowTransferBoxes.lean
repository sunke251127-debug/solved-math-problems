import Patterns.AxisFlowCompareStep

/-!
# Exchanging an unrestricted and a bounded coordinate

Compare the p summands of the bounded coordinates
at equal positive displacements. The two prefix
sums have a separate comparison with cost two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s r q w t v d i j : ℕ} {x E : ℝ}

theorem gate_compare (hp : 1 ≤ p) (s w : ℕ) (hv : v ≤ t)
    (hx : 0 ≤ x) (hq : (q:ℝ) ≤ x*(t+1)) (he : (1+x)^p ≤ E) :
    boxes p s (q+1) (t+p)*boxes p (s+1) w v ≤
    E*(boxes p s q t*boxes p (s+1) (w+1) (v+p)) := by
  rw [show boxes p s (q+1) = Conv.convolve (gate p) (boxes p s q) by rfl,
    show boxes p (s+1) (w+1) = Conv.convolve (gate p) (boxes p (s+1) w) by rfl,
    gate_eval,gate_eval,sum_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [if_pos (by omega : i ≤ t+p),if_pos (by omega : i ≤ v+p),
    show t+p-i=t+(p-i) by omega,show v+p-i=v+(p-i) by omega]
  have hu : (1+x)^(p-i) ≤ E :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+x) (Nat.sub_le p i)).trans he
  apply le_trans _ (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)))
  apply boxes_compare hp w hx
  intro a _
  rw [Nat.cast_succ]
  have hh : (v:ℝ) ≤ t := by exact_mod_cast hv
  have ht : (q:ℝ) ≤ x*(t+a+1) := hq.trans (mul_le_mul_of_nonneg_left (by linarith) hx)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (v:ℝ)+a+1 by positivity),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s),
    (show 0 ≤ (t:ℝ)+a+1 by positivity)]

theorem prefix_compare (p w : ℕ) (hv : v ≤ t) (hq : q ≤ s+3) :
    boxes p s q t * boxes p (s+2) w v ≤
    2*(boxes p (s+1) q t * boxes p (s+1) w v) := by
  have hl := (prefix_bounds p s q t).1
  have hu := (prefix_bounds p (s+1) w v).2
  rw [Nat.cast_succ] at hu
  have hh : ((s:ℝ)+q+1)*v ≤ 2*((s:ℝ)+1+1)*t := by
    apply mul_le_mul _ (by exact_mod_cast hv) (by positivity) (by positivity)
    have h : (q:ℝ) ≤ s+3 := by exact_mod_cast hq
    linarith only [h]
  have ha := boxes_nn p s q t
  have hb := boxes_nn p (s+1) w v
  have hc := mul_nonneg ha hb
  apply le_of_mul_le_mul_left _ (show 0 < ((s:ℝ)+q+1)*(s+1+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (show 0 ≤ (s:ℝ)+q+1 by positivity) ha),
    mul_le_mul_of_nonneg_right hl (mul_nonneg (show 0 ≤ (s:ℝ)+1+1 by positivity) hb),
    mul_le_mul_of_nonneg_right hh hc,
    mul_nonneg (show 0 ≤ ((s:ℝ)+q+1)*(s+1+1) by positivity) hc]

theorem transfer_boxes (hp : 1 ≤ p) (w : ℕ) (hv : v ≤ t) (hs : q ≤ s+3)
    (hx : 0 ≤ x) (hq : (q:ℝ) ≤ x*(t+1)) (he : (1+x)^p ≤ E) :
    boxes p s (q+1) (t+p) * boxes p (s+2) w v ≤
    2*E*(boxes p (s+1) q t * boxes p (s+1) (w+1) (v+p)) := by
  have hh : 0 ≤ E := le_trans (by positivity) he
  have ht := mul_le_mul (gate_compare hp s w hv hx hq he) (prefix_compare p w hv hs)
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_nonneg hh (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)))
  apply le_of_mul_le_mul_right _ (mul_pos (boxes_pos hp s q t) (boxes_pos hp (s+1) w v))
  linarith only [ht]

end Patterns.Weighted.AxisFlow
