import Patterns.AxisFlowTransferCounts

/-!
# Placing the tiles when the lower neighbor loses a dimer

An exchange is free if the lower neighbor has more
dimers and fewer ordinary tiles. Two applications of
the single-tile inequality control the remaining change.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p q w s k t v i j : ℕ}

theorem exchange_le (h : j ≤ i) (hw : q ≤ w) :
    placements q (i+1)*placements (w+1) j ≤
    placements (q+1) i*placements w (j+1) := by
  have hh : ((q:ℝ)+1)*(j+1) ≤ ((w:ℝ)+1)*(i+1) := by
    exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hw 1) (Nat.add_le_add_right h 1)
  have ht := mul_le_mul_of_nonneg_right hh
    (mul_pos (placements_pos (q+1) i) (placements_pos (w+1) j)).le
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+1)*(j+1) by positivity)
  have hl := congrArg (fun u => u*((j:ℝ)+1)*placements (w+1) j) (placements_exchange q i)
  have hr := congrArg (fun u => u*((i:ℝ)+1)*placements (q+1) i) (placements_exchange w j)
  dsimp only at hl hr
  linarith! only [hl,hr,ht]

theorem placement_step (hq : q ≤ w) (hn : 50*(w+j+1) ≤ 101*(q+i+1)) :
    placements q i*placements (w+1) j ≤ 101/50*(placements (q+1) i*placements w j) := by
  apply placements_product
  have hh : 50*((w:ℝ)+j+1) ≤ 101*(q+i+1) := by exact_mod_cast hn
  have ht : (q:ℝ)+1 ≤ w+1 := by exact_mod_cast Nat.add_le_add_right hq 1
  linarith! only [mul_le_mul ht hh (by positivity) (by positivity)]

theorem left_counts (hk : 278 ≤ k) (hi : j ≤ i) (hq : q+2 ≤ w)
    (hl : k ≤ 2*(q+i+2)) (hr : w+j+3 ≤ k+2) :
    placements q (i+1)*placements (w+3) j ≤
    41/10*(placements (q+3) i*placements w (j+1)) := by
  have h₁ := exchange_le hi (by omega : q ≤ w+2)
  have h₂ := placement_step (i:=i) (j:=j+1) (by omega : q+1 ≤ w+1) (by omega)
  have h₃ := placement_step (i:=i) (j:=j+1) (by omega : q+2 ≤ w) (by omega)
  have hn := mul_pos (placements_pos (q+3) i) (placements_pos w (j+1))
  linarith! only [h₁,h₂,h₃,hn]

end Patterns.Weighted.AxisFlow
