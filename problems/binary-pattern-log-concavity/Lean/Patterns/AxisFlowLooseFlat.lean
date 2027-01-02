import Patterns.AxisFlowLooseFive

/-!
# Preserving slack at width four

Returning one pair preserves both excess lengths.
The increase in the number of prefixes on the upper
side costs at most three. When the counts differ by
one, the two placement factors exchange places.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem flat_prefix (hv : v ≤ 2*(r+1)) (w : ℕ) :
    boxes 4 (r+1) w v ≤ 3*boxes 4 r w v := by
  have he : (v:ℝ) ≤ 2*(r+1) := by exact_mod_cast hv
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  linarith only [(prefix_bounds 4 r w v).2,
    mul_le_mul_of_nonneg_right he (boxes_nn 4 r w v)]

theorem flat_boxes (hv : v ≤ 2*(s+1+1)) (q w t : ℕ) :
    boxes 4 s q t * boxes 4 (s+2) (w+3) v ≤
    192*(boxes 4 (s+1) (q+3) t * boxes 4 (s+1) w v) := by
  have hl := four_gain 4 s q t (show 0+0 ≤ 0 by decide)
  simp only [zero_add,sum_range_one,boxes_zero (by decide : 1 ≤ 4),one_mul,Nat.add_zero] at hl
  have hu := four_tail 4 (s+1) w v 0
  simp only [sum_range_zero,zero_add,Nat.cast_ofNat,Nat.add_zero] at hu
  have hh : boxes 4 (s+2) (w+3) v ≤ 192*boxes 4 (s+1) w v := by
    linarith only [hu,flat_prefix hv w]
  linarith only [mul_le_mul hl hh (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)]

theorem flat_return (hk : 278 ≤ k) (hi : j ≤ i)
    (hq : q+2 ≤ w ∨ (w=q ∧ j=i))
    (hl : k ≤ 2*(q+i+2)) (hr : w+j+3 ≤ k+2)
    (hv : v ≤ 2*(s+1+1)) (t : ℕ) :
    piece 4 s q (i+1) t * piece 4 (s+2) (w+3) j v ≤
    1360*(piece 4 (s+1) (q+3) i t*piece 4 (s+1) w (j+1) v) := by
  have hn : placements q (i+1)*placements (w+3) j ≤
      41/10*(placements (q+3) i*placements w (j+1)) := by
    rcases hq with hq|⟨hw,hj⟩
    · exact left_counts hk hi hq hl hr
    subst w
    subst j
    rw [mul_comm (placements q (i+1))]
    exact le_mul_of_one_le_left (mul_pos (placements_pos _ _) (placements_pos _ _)).le
      (by norm_num)
  have he := mul_le_mul hn (flat_boxes hv q w t)
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_nonneg (by norm_num) (mul_pos (placements_pos _ _) (placements_pos _ _)).le)
  have hh := mul_nonneg (piece_nn 4 (s+1) (q+3) i t) (piece_nn 4 (s+1) w (j+1) v)
  unfold piece at hh ⊢
  linarith only [he,hh]

end Patterns.Weighted.AxisFlow
