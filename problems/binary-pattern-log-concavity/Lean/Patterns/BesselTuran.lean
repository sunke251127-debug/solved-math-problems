import Patterns.BesselJacobi

/-! The elementary Turán recurrence gives strict positivity for
each nontrivial full tilt. At the critical parameter it is an
exact geometric progression. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {a t : ℝ}

def turan (a t : ℝ) (k : ℕ) :=
  tilted a t (k+1)^2 - tilted a t k * tilted a t (k+2)

theorem turan_zero (ha : 0 < a) (t : ℝ) : turan a t 0 = jacobi a 0 * (1-t)^2 := by
  rw [turan,tilted_recurrence ha t 0,tilted_zero,tilted_one ha]
  ring

theorem turan_next (ha : 0 < a) (t : ℝ) (k : ℕ) :
    turan a t (k+1) = (1-t)^2 *
      ((jacobi a (k+1)-jacobi a k)*tilted a t (k+1)^2+jacobi a k*turan a t k) := by
  unfold turan
  rw [tilted_recurrence ha t (k+1),tilted_recurrence ha t k]
  ring

theorem turan_pos (ha : 3/2 ≤ a) (ht : t ≠ 1) (k : ℕ) : 0 < turan a t k := by
  have hp : 0 < a := by linarith
  have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr ht.symm)
  induction k with
  | zero =>
    rw [turan_zero hp]
    exact mul_pos (jacobi_pos hp _) hh
  | succ k ih =>
    rw [turan_next hp]
    exact mul_pos hh (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (jacobi_mono ha (Nat.le_succ _))) (sq_nonneg _))
      (mul_pos (jacobi_pos hp _) ih))

theorem bessel_closed (ha : 3/2 ≤ a) : GlobalClosed (bessel a) (bessel a) := by
  have hp : 0 < a := by linarith
  apply (global_closed_iff (bessel_ref hp) (bessel_ref hp)).mpr
  intro k
  apply (bessel_tilt_iff hp k).mpr
  intro t _
  by_cases ht : t=1
  · subst t
    have hh (i : ℕ) : tilted a 1 i = 1 := by
      have he : poly (bessel a) (bessel a) 1 i = bmass a i := by simp [poly,bmass]
      rw [tilted,he,div_self (bmass_pos hp _).ne']
    simp [hh]
  · exact (sub_pos.mp (turan_pos ha ht k)).le

theorem jacobi_critical (k : ℕ) : jacobi (3/2) k=1/16 := by
  cases k with
  | zero => norm_num [jacobi_zero (by norm_num : (0:ℝ) < 3/2)]
  | succ k =>
    rw [jacobi_succ (by norm_num : (0:ℝ) < 3/2)]
    field_simp
    ring

theorem turan_critical (t : ℝ) (k : ℕ) :
    turan (3/2) t k = ((1-t)^2/16)^(k+1) := by
  have hp : (0:ℝ) < 3/2 := by norm_num
  induction k with
  | zero => rw [turan_zero hp,jacobi_critical]; ring
  | succ k ih =>
    rw [turan_next hp,ih,jacobi_critical,jacobi_critical,pow_succ _ (k+1)]
    ring

end Patterns.Relative
