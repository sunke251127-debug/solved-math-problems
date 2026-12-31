import Patterns.AxisFlowSixSpreadGap

/-!
# The path polynomial on the cosine scale

The recurrence of the activity polynomial is the sine recurrence after rescaling.
This gives one root at every admissible angle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

def angle (n i : ℕ) : ℝ := i*π/((n:ℝ)+1)

def value (n i : ℕ) := (2*cos (angle n i))^2

theorem angle_add (n i j : ℕ) : angle n i+angle n j=angle n (i+j) := by
  unfold angle
  push_cast
  ring

theorem angle_pos (hi : 1 ≤ i) (n : ℕ) : 0 < angle n i := by
  have h : 0 < i := by omega
  unfold angle
  positivity

theorem angle_half (hi : i ≤ n/2) : angle n i < π/2 := by
  rw [angle,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_lt_mul_of_pos_right (show 2*(i:ℝ) < n+1 by
    exact_mod_cast (show 2*i < n+1 by omega)) pi_pos]

theorem cos_pos (hi : 1 ≤ i) (hu : i ≤ n/2) : 0 < cos (angle n i) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [angle_pos hi n,pi_pos],angle_half hu⟩

theorem sine_step (x y : ℝ) :
    2*cos x*sin (y+x)-sin y=sin (y+x+x) := by
  rw [sin_add (y+x) x,sin_add y x,cos_add y x]
  linarith only [congrArg (fun u => sin y*u) (sin_sq_add_cos_sq x)]

theorem formula (hx : 0 < cos x) (n : ℕ) :
    eval (-(1/(2*cos x)^2)) (path n)*(2*cos x)^n*sin x=sin (((n:ℝ)+1)*x) := by
  have he : -(1/(2*cos x)^2)*(2*cos x)^2 = -1 := by field_simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [path]
    | 1 =>
      simp only [path,eval_one,pow_one,one_mul,Nat.cast_one]
      rw [show (1+1)*x=x+x by ring,sin_add]
      ring
    | n+2 =>
      have ha := ih n (by omega)
      have hb := ih (n+1) (by omega)
      rw [path,eval_add,eval_mul,eval_X,pow_succ (2*cos x) (n+1),add_mul,add_mul]
      rw [show eval (-(1/(2*cos x)^2)) (path (n+1))*((2*cos x)^(n+1)*(2*cos x))*sin x =
            2*cos x*sin ((((n+1:ℕ):ℝ)+1)*x) by rw [← hb]; ring]
      rw [show -(1/(2*cos x)^2)*eval (-(1/(2*cos x)^2)) (path n)*
            ((2*cos x)^(n+1)*(2*cos x))*sin x = -sin (((n:ℝ)+1)*x) by
        rw [← ha,pow_succ (2*cos x) n]
        linarith only [congrArg (fun u =>
          eval (-(1/(2*cos x)^2)) (path n)*(2*cos x)^n*sin x*u) he]]
      push_cast
      convert sine_step x (((n:ℝ)+1)*x) using 1 <;> ring_nf

end PathPairs

end Patterns.Weighted.AxisFlow
