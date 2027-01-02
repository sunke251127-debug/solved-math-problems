import Patterns.AxisFlowTiltSegment

/-!
# Both sides of the modal height

In a band containing the mode and the current
integer the same bounds on q times the integer
work in either direction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

abbrev PathBound (s : ℕ) (q M L U : ℝ) (i j : ℕ) :=
  Segment s M L U (binHeight s q i) (binHeight s q j) (squareDist M i) (squareDist M j)

theorem Tilt.up (h : Tilt s q M) (hi : M < (i:ℝ)+1) (hj : i ≤ j)
    (hl : L ≤ q*((i:ℝ)+1)) (hu : q*j ≤ U) : PathBound s q M L U i j := by
  induction j,hj using Nat.le_induction with
  | base => exact Segment.flat _ _ _ _ _ _
  | succ j hj ih =>
    rw [Nat.cast_succ] at hu
    have hq := h.q_pos
    have hh := (show (i:ℝ) ≤ j by exact_mod_cast hj)
    have ht := ih (by linarith only [hu,hq])
    refine Segment.join ht (segment_unit h.pos (by positivity : 0 < q*((j:ℝ)+1))
      (hl.trans (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hq.le))
      hu ?_ (h.nn (j+1)) ?_ (Or.inr rfl))
    · linarith only [h.difference j]
    rw [squareDist,squareDist,Nat.cast_succ]
    linarith only [hi,hh]

theorem Tilt.down (h : Tilt s q M) (hi : (i:ℝ) ≤ M) (hj : j ≤ i)
    (hl : L ≤ q*((j:ℝ)+1)) (hu : q*i ≤ U) : PathBound s q M L U i j := by
  induction i,hj using Nat.le_induction with
  | base => exact Segment.flat _ _ _ _ _ _
  | succ i hj ih =>
    rw [Nat.cast_succ] at hi hu
    have hq := h.q_pos
    have hh := (show (j:ℝ) ≤ i by exact_mod_cast hj)
    have ht := ih (by linarith only [hi]) (by linarith only [hu,hq])
    refine Segment.join (segment_unit h.pos (by positivity : 0 < q*((i:ℝ)+1))
      (hl.trans (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hq.le))
      hu ?_ (h.nn (i+1)) ?_ (Or.inl rfl)) ht
    · linarith only [h.difference i]
    rw [squareDist,squareDist,Nat.cast_succ]
    linarith only [hi]

theorem Tilt.band (h : Tilt s q M) (hl : L ≤ q*M) (hu : q*M ≤ U)
    (hl' : L ≤ q*((j:ℝ)+1)) (hu' : q*j ≤ U) : PathBound s q M L U ⌊M⌋₊ j := by
  rcases le_total ⌊M⌋₊ j with hh|hh
  · have ht := Nat.lt_floor_add_one M
    exact h.up ht hh (hl.trans (mul_le_mul_of_nonneg_left ht.le h.q_pos.le)) hu'
  have ht := Nat.floor_le h.pos.le
  exact h.down ht hh hl' ((mul_le_mul_of_nonneg_left ht h.q_pos.le).trans hu)

end Patterns.Weighted.AxisFlow
