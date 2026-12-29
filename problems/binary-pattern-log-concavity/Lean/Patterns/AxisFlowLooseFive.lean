import Patterns.AxisFlowLooseReturn

/-!
# Deleting one pair at width five

Only one new unit of slack is available. Its
multiplicity recovers a factor of the score,
with an absolute loss in the comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem five_gain (hs : k ≤ s+1) (ht : t+1 ≤ 11) (q : ℕ) :
    (k:ℝ)/11*boxes 5 s q t ≤ boxes 5 (s+1) (q+3) (t+1) := by
  have ha := box_power (s:=s) (t:=t) (d:=1) 5 q (by decide : 0 < 11) ht
  have hb := four_gain 5 s q t (show 0+1 ≤ 1 by decide)
  simp only [zero_add,sum_range_one,boxes_zero (by decide : 1 ≤ 5),one_mul] at hb
  rw [pow_one,Nat.cast_ofNat] at ha
  have hh : (k:ℝ) ≤ s+1 := by exact_mod_cast hs
  have hf : (k:ℝ)/11 ≤ 1+(s:ℝ)/11 := by linarith only [hh]
  exact (mul_le_mul_of_nonneg_right hf (boxes_nn 5 s q t)).trans (ha.trans hb)

theorem five_drop (hp : p=5) (hs : k ≤ s+1)
    (ht : 5*(t+(p-4)) ≤ 11*p) (hv : v+2 ≤ 5*p)
    (hq : q ≤ w) (hr : w+j+1 ≤ 2*k) (i : ℕ) :
    10*((k:ℝ)*p)^2*(piece p s q (i+1) t * piece p (s+2) (w+1) j v) ≤
    10000000*(piece p (s+1) (q+3) i (t+(p-4))*piece p (s+1) w j (v+2)) := by
  subst p
  have hh := drop_counts hq hr i
  have hl := five_gain hs (by omega : t+1 ≤ 11) q
  have hu := drop_upper hs hv w
  have h₁ := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (show 0 ≤ ((k:ℝ)*5)^2 by positivity)
      (mul_nonneg (boxes_nn 5 s q t) (boxes_nn 5 (s+2) (w+1) v)))
  have h₂ := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (show 0 ≤ (k:ℝ)*(5:ℝ)^2 by positivity)
      (mul_nonneg (mul_pos (placements_pos (q+3) i) (placements_pos w j)).le (boxes_nn 5 s q t)))
  have h₃ := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (mul_pos (placements_pos (q+3) i) (placements_pos w j)).le
      (boxes_nn 5 (s+1) w (v+2)))
  have hn := mul_nonneg (piece_nn 5 (s+1) (q+3) i (t+(5-4))) (piece_nn 5 (s+1) w j (v+2))
  unfold piece at hn ⊢
  simp only [Nat.cast_ofNat,show (5:ℕ)-4=1 from rfl] at h₁ h₂ h₃ hn ⊢
  linarith! only [h₁,h₂,h₃,hn]

end Patterns.Weighted.AxisFlow
