import Mathlib.Analysis.Complex.RealDeriv
import Patterns.AxisFlowArcPhase

/-!
# Taylor remainders on the closed left half plane

Use integration along the radius of a complex
argument. The real part stays nonpositive and
no exponential loss appears in the estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def phaseRest (X : ℂ) : ℕ → ℂ
  | 0 => Complex.exp X
  | n+1 => phaseRest X n-X^n/(n.factorial:ℂ)

theorem phase_rest_deriv (X : ℂ) (n : ℕ) :
    HasDerivAt (fun Y => phaseRest Y (n+1)) (phaseRest X n) X := by
  induction n with
  | zero =>
    simpa only [phaseRest,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
      using (Complex.hasDerivAt_exp X).sub_const 1
  | succ n ih =>
    have he := ih.sub (((hasDerivAt_id' X).fun_pow (n+1)).div_const
      (↑((n+1).factorial):ℂ))
    have hp : (↑(n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show (fun Y => phaseRest Y (n+1+1)) =
      (fun Y => phaseRest Y (n+1)-Y^(n+1)/(↑((n+1).factorial):ℂ)) from rfl]
    convert he using 1
    rw [show phaseRest X (n+1) = phaseRest X n-X^n/(↑(n.factorial):ℂ) from rfl,
      Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,mul_one]
    rw [mul_div_mul_left _ _ hp]

theorem phase_rest_cont (X : ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => phaseRest (t*X) n) := by
  induction n with
  | zero => simp only [phaseRest]; fun_prop
  | succ n ih =>
    exact ih.sub (show Continuous (fun t : ℝ => ((t:ℂ)*X)^n/(n.factorial:ℂ)) by fun_prop)

theorem phase_rest_int (X : ℂ) (n : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, phaseRest (t*X) n*X) = phaseRest X (n+1) := by
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => phaseRest (u*X) (n+1)) (phaseRest (t*X) n*X) t := by
    have hh := (phase_rest_deriv ((t:ℂ)*X) n).comp (t:ℂ)
      ((hasDerivAt_id' (t:ℂ)).mul_const X)
    simpa only [Function.comp_def,one_mul] using hh.comp_ofReal
  have ht : ∀ j : ℕ, phaseRest 0 (j+1) = 0 := by
    intro j
    induction j with
    | zero => simp [phaseRest]
    | succ j ih => rw [phaseRest,ih,zero_pow (by omega),zero_div,sub_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((phase_rest_cont X n).mul continuous_const |>.intervalIntegrable _ _)]
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,ht,sub_zero]

end Patterns.Weighted.AxisFlow
