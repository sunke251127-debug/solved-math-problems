import Patterns.AxisFlowLooseRapid

/-!
# Returning a lower dimer

Close to the edge the new growth estimate pays
for deleting the dimer. Farther away a direct
transfer works with a smaller lower bound on
the first four factors of the prefix count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_drop (hp : 6 ≤ p) (hk : 1000000000 ≤ k) (hs : k ≤ s+1)
    (ht : 5*(t+(p-4)) ≤ 11*p) (hv : v+2 ≤ 5*p)
    (hq : q ≤ w) (hr : w+j+1 ≤ 2*k) (i : ℕ) :
    10*((k:ℝ)*p)^2*(piece p s q (i+1) t * piece p (s+2) (w+1) j v) ≤
    piece p (s+1) (q+3) i (t+(p-4))*piece p (s+1) w j (v+2) := by
  have hh := drop_counts hq hr i
  have hl := loose_rapid hp hk hs ht q
  have hu := drop_upper hs hv w
  have h₁ := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (show 0 ≤ ((k:ℝ)*p)^2 by positivity)
      (mul_nonneg (boxes_nn p s q t) (boxes_nn p (s+2) (w+1) v)))
  have h₂ := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (show 0 ≤ (k:ℝ)*(p:ℝ)^2 by positivity)
      (mul_nonneg (mul_pos (placements_pos (q+3) i) (placements_pos w j)).le (boxes_nn p s q t)))
  have h₃ := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (mul_pos (placements_pos (q+3) i) (placements_pos w j)).le
      (boxes_nn p (s+1) w (v+2)))
  have hn := mul_nonneg (piece_nn p (s+1) (q+3) i (t+(p-4))) (piece_nn p (s+1) w j (v+2))
  unfold piece at hn ⊢
  linarith! only [h₁,h₂,h₃,hn]

theorem loose_keep (hp : 5 ≤ p) :
    1/125*(p:ℝ)^4 ≤ ∑ i ∈ range (p-4+1), boxes p 0 3 i := by
  have hh : (5:ℝ) ≤ p := by exact_mod_cast hp
  refine le_trans ?_ (four_keep (a:=2/5) (b:=3/5) (c:=4/5) (d:=1)
    (by omega : p-4 < p) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  all_goals rw [Nat.cast_sub (by omega : 4 ≤ p),Nat.cast_ofNat]; linarith only [hh]

theorem loose_four (hp : 5 ≤ p) (q : ℕ)
    (hs : 25*(r+w) ≤ 51*s) (hv : 51*t+26*(p-4) ≤ 25*v)
    (ht : 25*(v+r+1) ≤ 18*p*(r+1)) :
    boxes p s q t * boxes p (r+1) (w+3) (v+(p-4)) ≤
    91*(boxes p (s+1) (q+3) (t+(p-4))*boxes p r w v) := by
  have ha := boxes_nn p s q t
  have hb := boxes_nn p r w v
  have hc := boxes_nn p (s+1) (q+3) (t+(p-4))
  have hm := four_gain p s q t (show p-4+0 ≤ p-4 by omega)
  have hl := le_trans (mul_le_mul_of_nonneg_right (loose_keep hp) ha) hm
  have hu := mul_le_mul_of_nonneg_right (four_tail p r w v (p-4)) ha
  have he := four_common (by omega : 1 ≤ p) q hs hv
  have hr := mul_le_mul_of_nonneg_right (four_reserve p r w v ht) ha
  linarith! only [hu,he,hr,mul_le_mul_of_nonneg_right hl hb,mul_nonneg hc hb]

theorem loose_return (hp : 5 ≤ p) (hk : 278 ≤ k) (hi : j ≤ i) (hq : q+2 ≤ w)
    (hl : k ≤ 2*(q+i+2)) (hr : w+j+3 ≤ k+2)
    (hs : 25*(s+1+w) ≤ 51*s) (hv : 51*t+26*(p-4) ≤ 25*v)
    (ht : 25*(v+(s+1)+1) ≤ 18*p*(s+1+1)) :
    piece p s q (i+1) t * piece p (s+2) (w+3) j (v+(p-4)) ≤
    1360*(piece p (s+1) (q+3) i (t+(p-4))*piece p (s+1) w (j+1) v) := by
  have hn := left_counts hk hi hq hl hr
  have hc := loose_four hp q hs hv ht
  have he := mul_le_mul hn hc
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_nonneg (by norm_num) (mul_pos (placements_pos _ _) (placements_pos _ _)).le)
  have hh := mul_nonneg (piece_nn p (s+1) (q+3) i (t+(p-4))) (piece_nn p (s+1) w (j+1) v)
  unfold piece at hh ⊢
  linarith! only [he,hh]

end Patterns.Weighted.AxisFlow
