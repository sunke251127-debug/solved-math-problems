import Patterns.AxisFlowPhaseRest

/-!
# First and second order bounds for the unit phases

Each bound is global in the angle, including
when a centered step is longer than one turn.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem phase_rest_bound (hx : X.re ≤ 0) (n : ℕ) :
    ‖phaseRest X n‖ ≤ ‖X‖^n/(n.factorial:ℝ) := by
  induction n generalizing X with
  | zero =>
    simpa only [phaseRest,Complex.norm_exp,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
      using Real.exp_le_one_iff.mpr hx
  | succ n ih =>
    rw [← phase_rest_int]
    let C := ‖X‖^(n+1)/(n.factorial:ℝ)
    have hh : ‖∫ t : ℝ in (0:ℝ)..1, phaseRest (t*X) n*X‖ ≤
        ∫ t : ℝ in (0:ℝ)..1, C*t^n := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        ((show Continuous (fun t : ℝ => C*t^n) by fun_prop).intervalIntegrable _ _)
      apply Eventually.of_forall
      intro t ht
      have hu := ht.1.le
      have hv : ((t:ℂ)*X).re ≤ 0 := by
        simpa using mul_nonpos_of_nonneg_of_nonpos hu hx
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (ih hv) (norm_nonneg X)).trans_eq ?_
      rw [norm_mul,Complex.norm_of_nonneg hu]
      dsimp [C]
      ring
    refine hh.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [C]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

def phaseUnit (t : ℝ) : ℂ := Complex.exp (Complex.I*t)

theorem phase_norm_one (t : ℝ) : ‖phaseUnit t‖ = 1 := by
  simp [phaseUnit,Complex.norm_exp]

theorem phase_join (u v : ℝ) : phaseUnit (u+v) = phaseUnit u*phaseUnit v := by
  unfold phaseUnit
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_power (t : ℝ) (n : ℕ) : phaseUnit t^n = phaseUnit ((n:ℝ)*t) := by
  induction n with
  | zero => simp [phaseUnit]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,phase_join]

theorem phase_unit_le (t : ℝ) : ‖phaseUnit t-1‖ ≤ |t| := by
  have ht := phase_rest_bound (X:=Complex.I*t) (by simp) 1
  simpa [phaseRest,phaseUnit,norm_mul] using ht

theorem phase_quad (t : ℝ) : ‖phaseUnit t-1-Complex.I*t‖ ≤ t^2/2 := by
  have ht := phase_rest_bound (X:=Complex.I*t) (by simp) 2
  simpa [phaseRest,phaseUnit,norm_mul,Nat.factorial, sq_abs] using ht

end Patterns.Weighted.AxisFlow
