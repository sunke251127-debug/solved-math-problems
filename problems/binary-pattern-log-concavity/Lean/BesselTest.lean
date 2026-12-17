import Patterns.BesselPair

/-! Equality at the Bessel threshold, a concrete failure in column
two and obstructions to mixing independent orders or scales. -/

noncomputable section
namespace Patterns.Relative
open Length

example : GlobalClosed (bessel (3/2)) (bessel (3/2)) :=
  bessel_closed le_rfl

example : GlobalClosed (bessel 2) (bessel 2) :=
  bessel_closed (by norm_num)

example : ¬ GlobalClosed (bessel (1/2)) (bessel (1/2)) := by
  rw [bessel_iff (by norm_num : (0:ℝ) < 1/2)]
  norm_num

example : turan (1/2) (3/2) 1 < 0 := by
  convert bessel_witness (a := 1/2) (by norm_num) (by norm_num) using 2
  norm_num

example : turan (3/2) 3 2 = 1/64 := by
  rw [turan_critical]
  norm_num

example : ¬ GlobalClosed (bessel 2) (bessel 3) := by
  rw [bessel_sequence_iff (by norm_num) (by norm_num)]
  norm_num

example : ¬ GlobalClosed (bweight 2 3) (bweight 2 4) := by
  rw [bessel_pair_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : GlobalClosed (law 1 0) (law 4 0) :=
  poisson_closed (by norm_num) (by norm_num)

example : ¬ GlobalClosed (law 1 0) (law 1 (2/5)) := by
  rw [quadratic_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example (k : ℕ) :
    ∃ m, k+2 ≤ m ∧ ∃ F, Ref m F ∧ ∀ i ≤ k+2, F i=bessel 1 i :=
  (bessel_ref zero_lt_one).complete k

example (a b : Coeffs) (ha : LogRow a) (hb : LogRow b) :
    LogRow (mix (bessel 3) (bessel 3) a b / bmass 3) :=
  bessel_closed (a := 3) (by norm_num) _ _ ha hb

end Patterns.Relative
