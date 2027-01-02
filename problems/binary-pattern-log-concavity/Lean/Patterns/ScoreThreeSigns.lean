import Patterns.ScoreThreePlaced

/-!
# The three exceptional polynomials with their literal signs

Away from the cap the odd term is active. Clearing the strictly
positive denominators preserves both equality and strict failure.
The cap and z = 0 are included in the final equivalences.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Placed
open Axis FiniteAxis Joint Low

variable {d : Track} {P K u : ℕ} {c : Center} {z : ℝ}

private theorem identity {Z : ℝ} (w : Family Z) (n : ℕ) (hp : 1 ≤ P)
    (hi : 0 < w.words n 3) :
    (w.gap false n 3 - oddGap 3 (w.z/(P:ℝ)^2)) *
      (5*(w.words n 3)^2*((P:ℝ)^3+2*P*w.z)^2) = 4*comparison w P n := by
  have hh : (0:ℝ) < P := by exact_mod_cast hp
  have hz := w.hz
  rw [oddGap, IntPoly.loss_eq hp]
  have hf : IntPoly.value w.z (IntPoly.fib P 3) = (P:ℝ)^3+2*P*w.z := by
    norm_num [IntPoly.fib,IntPoly.add,IntPoly.times,IntPoly.value]
    ring
  rw [hf]
  norm_num [Family.gap,scale,comparison,difference]
  field_simp
  ring

variable (h : Placed d P c u)
include h

theorem sign_odd (hz : 0 < z) :
    (c.gap z = oddGap 3 (z/(P:ℝ)^2) ↔ d.poly u z = 0) ∧
    (c.gap z < oddGap 3 (z/(P:ℝ)^2) ↔ d.poly u z < 0) := by
  let w := c.atWeight z hz.le
  have hi := h.supported hz
  rw [h.score] at hi
  have he := identity w c.n h.hp hi
  have hw : w.gap false c.n 3 = c.gap z := by
    unfold Center.gap
    rw [h.score]
    rfl
  rw [hw,h.counts hz.le] at he
  have hv : w.z = z := rfl
  rw [hv] at he
  have hp := h.hp
  have hi' : 0 < w.words c.n 3 := hi
  have ht : 0 < 5*(w.words c.n 3)^2*((P:ℝ)^3+2*P*z)^2 := by positivity
  constructor
  · rw [← sub_eq_zero,← mul_eq_zero_iff_right ht.ne',he]
    simp
  constructor
  · intro hn
    have hg := mul_neg_of_neg_of_pos (sub_neg.mpr hn) ht
    rw [he] at hg
    linarith only [hg]
  intro hn
  have hg := mul_neg_of_pos_of_neg (show (0:ℝ) < 4 by norm_num) hn
  rw [← he] at hg
  exact sub_neg.mp (neg_of_mul_neg_left hg ht.le)

theorem signs (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) :
    (contact P K c z ↔ d.poly u z = 0) ∧ (fails P K c z ↔ d.poly u z < 0) := by
  have h₁ : 1 ≤ K := by omega
  have hf := h.fits (show K ≤ 3 by omega)
  have hj : firstOddAtLeast K = 3 := odd_eq h₁ (by omega) (by omega)
  by_cases hc : 0 ≤ firstCoeff P (firstOddAtLeast K) z
  · have hn : 0 < d.poly u z :=
      d.positive (by positivity) hz (by rwa [hj,h.cutoff] at hc)
    have ht : 0 < c.row z c.k → reference P K z < c.gap z := fun hi =>
      strict h.hp h₁ ⟨hz,hc⟩ hf hi h.score
    exact ⟨iff_of_false (fun hh => (ht hh.2.1).ne hh.2.2.symm) hn.ne',
      iff_of_false (fun hh => (ht hh.2.1).asymm hh.2.2) hn.not_gt⟩
  have hv : 0 < z := hz.lt_of_ne (fun he => by
    rw [← he,coeff_zero h.hp] at hc
    exact hc (by positivity))
  have hi := h.supported hv
  have hr := reference_odd h.hp hz (not_le.mp hc).le
  rw [hj] at hr
  simpa only [contact,fails,hf,hi,true_and,hr] using h.sign_odd hv

end Patterns.Weighted.ScoreThree.Placed
