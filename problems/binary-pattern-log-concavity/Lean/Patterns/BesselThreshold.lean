import Patterns.BesselTuran

/-! For parameters below 3/2 only the triple of scores 1,2,3
is needed. The failing tilt is the rational expression 6/(2a+3). -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {a : ℝ}

theorem turan_second (ha : 0 < a) (t : ℝ) :
    16*(2*a+1)^2*(2*a+3)*turan a t 1 =
      (1-t)^2*((2*a-3)*(2*a+1)*(1+t)^2+(2*a+3)*(1-t)^2) := by
  rw [turan_next ha t 0,jacobi_first ha,turan_zero ha,tilted_one ha,jacobi_zero ha]
  field_simp
  ring

theorem bessel_witness (ha : 0 < a) (h : a < 3/2) :
    turan a (6/(2*a+3)) 1 < 0 := by
  let t := 6/(2*a+3)
  have ht : 1 < t := by
    unfold t
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have he : (2*a+3)*(1-t) = 2*a-3 := by
    unfold t
    field_simp
    ring
  have hb : 0 < (2*a+1)*(1+t)^2+(1-t) := by
    linarith only [mul_pos ha (sq_pos_of_pos (by linarith : 0 < 1+t)),
      sq_nonneg t,ht]
  apply neg_of_mul_neg_right _ (by positivity : (0:ℝ) ≤ 16*(2*a+1)^2*(2*a+3))
  rw [turan_second ha]
  apply mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne))
  rw [sq (1-t),← mul_assoc,he]
  linarith only [mul_neg_of_neg_of_pos (by linarith : 2*a-3 < 0) hb]

/-- Classification for all relative log-concave multipliers, with
arbitrary interval supports and zeros, including unbounded supports. -/
theorem bessel_iff (ha : 0 < a) :
    GlobalClosed (bessel a) (bessel a) ↔ 3/2 ≤ a := by
  refine ⟨?_,bessel_closed⟩
  intro h
  by_contra! hl
  have ht := (global_closed_iff (bessel_ref ha) (bessel_ref ha)).mp h 1
  exact (bessel_witness ha hl).not_ge (sub_nonneg.mpr
    ((bessel_tilt_iff ha 1).mp ht _ (by positivity)))

/-- For this family, global closure is equivalent to passing just
one explicit second-column test. -/
theorem bessel_single (ha : 0 < a) :
    GlobalClosed (bessel a) (bessel a) ↔ 0 ≤ turan a (6/(2*a+3)) 1 := by
  constructor
  · intro h
    have ht := (global_closed_iff (bessel_ref ha) (bessel_ref ha)).mp h 1
    exact sub_nonneg.mpr ((bessel_tilt_iff ha 1).mp ht _ (by positivity))
  · intro h
    exact bessel_closed (le_of_not_gt (fun hl => (bessel_witness ha hl).not_ge h))

end Patterns.Relative
