import Patterns.TiltPowers
import Patterns.TiltNecessity

/-! Two different capacities, boundary equality in the ratio hypothesis,
an obstruction from the conditional mean, and the subinterval counterexample. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

private def one (i : ℕ) : ℝ := if i=0 then 1 else if i=1 then 1 else 0
private def two (i : ℕ) : ℝ := if i ≤ 2 then (if i=1 then 2 else 1) else 0

private theorem one_ok : Ref 1 one := by
  apply ref_of_curves
  · constructor
    · intro i hi
      unfold one
      split_ifs <;> first | omega | norm_num
    · intro i hi
      simp [one,show i ≠ 0 by omega,show i ≠ 1 by omega]
  · intro j h; omega
  · intro j h; omega

private theorem two_ok : Ref 2 two := by
  apply ref_of_curves
  · refine ⟨fun i hi => ?_,fun i hi => if_neg hi.not_ge⟩
    unfold two
    rw [if_pos hi]
    split <;> norm_num
  · intro j h
    rw [show j=0 by omega]
    norm_num [curve,two,convolve,sum_range_succ,one,band]
  · intro j h
    rw [show j=0 by omega]
    norm_num [curve,rev,two,convolve,sum_range_succ,one,band]

private theorem pair_ok : Closed 1 2 one two := by
  apply (closed_iff one_ok two_ok).mpr
  intro k hk t ht
  rcases (show k=0 ∨ k=1 by omega) with h|h <;>
    rw [h] <;>
    norm_num [poly,ratio,two,convolve,sum_range_succ,one,band] <;>
    linarith only [sq_nonneg (t-1)]

example (k : ℕ) : two 0 ^ 1 * parts one 2 k = one 0 ^ 2 * parts two 1 k :=
  pair_ok.powers one_ok.toBase two_ok.toBase (by decide) (by decide) k

example : splitMean one two 2 = 2/3 := by
  have h := pair_ok.split one_ok.toBase two_ok.toBase (k := 2) (by decide)
  norm_num at h
  linarith

example : ¬ Closed 2 2 two ones3 := by
  intro h
  have he := h.same two_ok.toBase ones_base (by decide) 1
  norm_num [two,convolve,sum_range_succ,one,ones3,band] at he

example : Test ones3 ones3 1 (4/9) ∧ ¬ Universal 2 2 ones3 ones3 1 (4/9) :=
  ⟨ones_test,ones_miss (by norm_num)⟩

example : ¬ Forward 2 ones3 := by
  intro h
  have he := h 0 (by decide)
  rw [ones_curve] at he
  norm_num at he

example (m n k : ℕ) (f g : Coeffs) (hf : Ref m f) (hg : Ref n g)
    (r : ℝ) (hr : 0 ≤ r) (h : ¬ Universal m n f g k r) :
    ∃ t : ℝ, 0 < t ∧ r*poly f g t (k+1)^2 < poly f g t k * poly f g t (k+2) := by
  rw [universal_iff_test hf hg hr,Test] at h
  push Not at h
  exact h

end Patterns.Relative
