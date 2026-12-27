import Patterns.AxisFlowTiltPeak

/-!
# A uniform cut at four fifths of the maximum

The denominator in the neighboring height ratio grows
at most linearly in the distance. The drop grows
quadratically, including beyond the lower support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

theorem Tilt.far (h : Tilt s q M) (hd : 29/50*M^2 ≤ s*d^2) :
    M*(M+|d|)/2 ≤ s*(d^2-1/4) := by
  have ht := mul_le_mul_of_nonneg_right
    (show (256:ℝ) ≤ s by exact_mod_cast h.order) (sq_nonneg d)
  have hm : M ≤ M^2 := by nlinarith only [h.large,sq_nonneg (M-1)]
  linarith only [hd,ht,hm,h.size,h.pos,sq_nonneg (M-10*|d|),sq_abs d]

theorem Tilt.tail_bound (h : Tilt s q M) (hj : 29/50*M^2 ≤ (s:ℝ)*squareDist M j) :
    binHeight s q j ≤ 4/5*binHeight s q ⌊M⌋₊ := by
  have hu : M*(M+|((j:ℝ)+1/2-M)|)/2 ≤
      (s:ℝ)*(squareDist M j-squareDist M ⌊M⌋₊) :=
    (h.far (d:=(j:ℝ)+1/2-M) hj).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h.distance _) (Nat.cast_nonneg _))
  have hh := (mul_le_mul_of_nonneg_right hu (h.nn j)).trans (h.raw_path j).lower
  have hp := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < M*(M+|((j:ℝ)+1/2-M)|) by positivity)
  linarith only [hh]

theorem tilted_transfer (hu : 0 < u) (ha : 0 ≤ A) (_hb : 0 ≤ B) (hh : B ≤ A)
    (hl : (u-5/8*x)*A ≤ u*B) (ht : 29/50*u ≤ x → B ≤ 4/5*A) :
    (x-u/2)*B ≤ 4/5*(x-12/25*u)*A := by
  rcases le_total (29/50*u) x with h|h
  · have hv : 0 ≤ x-u/2 := by linarith only [hu,h]
    linarith only [mul_le_mul_of_nonneg_left (ht h) hv,mul_nonneg hu.le ha]
  rcases le_total (u/2) x with he|he
  · linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right h ha]
  apply le_of_mul_le_mul_left _ hu
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he),
    mul_nonneg (sq_nonneg (x-41/100*u)) ha,mul_nonneg (sq_nonneg u) ha]

theorem Tilt.transfer (h : Tilt s q M) (j : ℕ) :
    (s*squareDist M j-M^2/2)*binHeight s q j ≤
      4/5*(s*squareDist M j-12/25*M^2)*binHeight s q ⌊M⌋₊ := by
  apply tilted_transfer (pow_pos h.pos 2) h.peak_pos.le (h.nn j) (h.peak j)
  · linarith only [h.floor_bound j]
  exact h.tail_bound

end Patterns.Weighted.AxisFlow
