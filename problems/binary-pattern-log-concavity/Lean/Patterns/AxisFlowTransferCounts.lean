import Patterns.AxisFlowTwoPieces
import Patterns.AxisFlowTransferBoxes

/-!
# Tiling placements after moving one dimer to the left

Holding the total number of tiles fixed gives the
binomial identity. It cancels most of the cost
of exchanging the two types of coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p s r q w t v d i j : ℕ} {x E : ℝ}

theorem placements_symm (q i : ℕ) : placements q i = placements i q := by
  rw [placements,placements,Nat.add_comm i q,← Nat.choose_symm (by omega : i ≤ q+i),
    Nat.add_sub_cancel]

theorem placements_exchange (q i : ℕ) :
    ((q:ℝ)+1)*placements (q+1) i = ((i:ℝ)+1)*placements q (i+1) := by
  rw [placements_next,placements_symm q (i+1),placements_next,
    placements_symm i q,add_comm (q:ℝ) i]

theorem transfer_counts (hi : i ≤ j)
    (hq : 2*E*(w+1) ≤ 25*((q:ℝ)+1)) :
    2*E*(placements (q+1) i * placements w (j+1)) ≤
    25*(placements q (i+1)*placements (w+1) j) := by
  have hh : 2*E*(w+1)*(i+1) ≤ 25*((q:ℝ)+1)*(j+1) :=
    mul_le_mul hq (by exact_mod_cast Nat.add_le_add_right hi 1) (by positivity) (by positivity)
  have hp := mul_le_mul_of_nonneg_right hh
    (mul_pos (placements_pos q (i+1)) (placements_pos (w+1) j)).le
  apply le_of_mul_le_mul_left _ (show 0 < ((q:ℝ)+1)*(j+1) by positivity)
  have hl := congrArg (fun u => u*((j:ℝ)+1)*placements w (j+1)*(2*E)) (placements_exchange q i)
  have hr := congrArg (fun u => u*((i:ℝ)+1)*placements q (i+1)*(2*E)) (placements_exchange w j)
  dsimp only at hl hr
  linarith only [hp,hl,hr]

theorem transfer_cost (hp : 1 ≤ p) (hi : i ≤ j) (hv : v ≤ t) (hs : q ≤ s+3)
    (hx : 0 ≤ x) (hq : (q:ℝ) ≤ x*(t+1)) (he : (1+x)^p ≤ E)
    (hw : 2*E*(w+1) ≤ 25*((q:ℝ)+1)) :
    piece p s (q+1) i (t+p) * piece p (s+2) w (j+1) v ≤
    25*(piece p (s+1) q (i+1) t * piece p (s+1) (w+1) j (v+p)) := by
  have h₁ := transfer_boxes hp w hv hs hx hq he
  have h₂ := transfer_counts hi hw
  have hl := mul_le_mul_of_nonneg_left h₁
    (mul_pos (placements_pos (q+1) i) (placements_pos w (j+1))).le
  have hr := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (boxes_nn p (s+1) q t) (boxes_nn p (s+1) (w+1) (v+p)))
  unfold piece
  linarith only [hl,hr]

end Patterns.Weighted.AxisFlow
