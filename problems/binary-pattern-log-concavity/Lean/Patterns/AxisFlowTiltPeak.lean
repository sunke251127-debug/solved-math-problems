import Patterns.AxisFlowTiltBoth

/-!
# A quadratic lower bound at every integer

The bound is nontrivial only within a tenth
of M. In this range q times every successive
integer exceeds four fifths of M.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

theorem Tilt.distance (h : Tilt s q M) : squareDist M ⌊M⌋₊ ≤ 1/4 := by
  have ht := mul_nonneg (sub_nonneg.mpr (Nat.floor_le h.pos.le))
    (sub_nonneg.mpr (Nat.lt_floor_add_one M).le)
  rw [squareDist]
  linarith only [ht]

theorem Tilt.raw_path (h : Tilt s q M) (j : ℕ) :
    PathBound s q M 0 (M+|((j:ℝ)+1/2-M)|) ⌊M⌋₊ j := by
  have hq := h.q_pos
  have hm := h.pos
  refine h.band (by positivity) ?_ (by positivity) ?_
  · linarith only [mul_le_of_le_one_left hm.le h.upper.le,abs_nonneg ((j:ℝ)+1/2-M)]
  linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) j) h.upper.le,
    le_abs_self ((j:ℝ)+1/2-M)]

theorem Tilt.peak (h : Tilt s q M) (j : ℕ) :
    binHeight s q j ≤ binHeight s q ⌊M⌋₊ :=
  (h.raw_path j).fall

theorem Tilt.near (h : Tilt s q M) (hj : (s:ℝ)*squareDist M j ≤ 8/5*M^2) :
    4/5*M ≤ q*((j:ℝ)+1) := by
  have hh : 256*squareDist M j ≤ (s:ℝ)*squareDist M j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h.order) (sq_nonneg _)
  rw [squareDist] at hj hh
  have hv : 9/10*M ≤ (j:ℝ)+1 := by
    by_contra! ht
    have hs := pow_le_pow_left₀ (by linarith only [h.pos] : 0 ≤ M/10)
      (show M/10 ≤ M-((j:ℝ)+1/2) by linarith only [ht]) 2
    linarith only [hs,hh,hj,show 0 < M^2 by exact pow_pos h.pos _]
  linarith only [hv,h.pos,mul_le_mul_of_nonneg_right h.lower (by positivity : 0 ≤ (j:ℝ)+1)]

theorem Tilt.floor_bound (h : Tilt s q M) (j : ℕ) :
    (M^2-5/8*s*squareDist M j)*binHeight s q ⌊M⌋₊ ≤ M^2*binHeight s q j := by
  rcases le_total ((s:ℝ)*squareDist M j) (8/5*M^2) with ht|ht
  · have hf : 4/5*M ≤ q*M := by
      linarith only [mul_le_mul_of_nonneg_right h.lower h.pos.le,h.pos]
    have hx := h.band hf (le_max_left _ (q*j)) (h.near ht) (le_max_right _ _)
    have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s)
      (show 0 ≤ squareDist M ⌊M⌋₊ from sq_nonneg _)) h.peak_pos.le
    linarith only [hx.upper,hn]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) h.peak_pos.le)
    (mul_nonneg (sq_nonneg _) (h.nn _))

end Patterns.Weighted.AxisFlow
