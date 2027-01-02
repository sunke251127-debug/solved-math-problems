import Patterns.AxisFlowUnmoved

/-!
# The tiling multiplicity in a product of neighbors

Store the number of ordinary and double tiles separately.
A single binomial identity controls the multiplicities
when neither dimer count moves.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {q w i j s t v p : ℕ}

def placements (q i : ℕ) : ℝ := ((q+i).choose i:ℝ)

theorem placements_pos (q i : ℕ) : 0 < placements q i := by
  unfold placements
  exact_mod_cast Nat.choose_pos (by omega : i ≤ q+i)

theorem placements_next (q i : ℕ) :
    ((q:ℝ)+1)*placements (q+1) i = ((q:ℝ)+i+1)*placements q i := by
  have he := Nat.choose_mul_succ_eq (q+i) i
  rw [show q+i+1-i=q+1 by omega] at he
  rw [placements,placements,show q+1+i=q+i+1 by omega]
  have hh := congrArg (Nat.cast (R:=ℝ)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  linarith only [hh]

theorem placements_product {b : ℝ}
    (h : ((q:ℝ)+1)*((w:ℝ)+j+1) ≤ b*(w+1)*(q+i+1)) :
    placements q i*placements (w+1) j ≤ b*(placements (q+1) i*placements w j) := by
  apply le_of_mul_le_mul_left _ (show 0 < ((q:ℝ)+1)*(w+1) by positivity)
  have hl := congrArg (fun x : ℝ => x*((w:ℝ)+1)*placements w j*b) (placements_next q i)
  have hu := congrArg (fun x : ℝ => x*((q:ℝ)+1)*placements q i) (placements_next w j)
  have ht := mul_le_mul_of_nonneg_right h
    (mul_pos (placements_pos q i) (placements_pos w j)).le
  dsimp only at hl hu
  linarith only [hl,hu,ht]

theorem placements_large (h : i ≥ j) (hw : q ≤ w) :
    placements q i*placements (w+1) j ≤ placements (q+1) i*placements w j := by
  rw [← one_mul (placements (q+1) i*placements w j)]
  apply placements_product
  have hh : ((q:ℝ)+1)*j ≤ ((w:ℝ)+1)*i := by
    exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hw 1) h
  linarith only [hh]

theorem placements_small (hq : q+1 < 3*(w+2)) (h : w+j+1 ≤ q+i+3) (ht : 6 ≤ q+i+1) :
    placements q i*placements (w+1) j ≤ 8*(placements (q+1) i*placements w j) := by
  apply placements_product
  have hu : (q:ℝ)+1 ≤ 6*(w+1) := by exact_mod_cast (show q+1 ≤ 6*(w+1) by omega)
  have hv : 3*((w:ℝ)+j+1) ≤ 4*(q+i+1) := by
    exact_mod_cast (show 3*(w+j+1) ≤ 4*(q+i+1) by omega)
  linarith only [mul_le_mul hu hv (by positivity) (by positivity)]

end Patterns.Weighted.AxisFlow
