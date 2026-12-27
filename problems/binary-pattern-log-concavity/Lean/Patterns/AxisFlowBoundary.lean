import Patterns.AxisFlowShorten
import Patterns.AxisFlowMark

/-!
# The possible leading boundary contribution

The extra summand has one fewer ordinary tile position.
It contributes to the score but can never serve as the
marked ordinary tile. Keep this correction explicitly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

abbrev Layer := ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ

def front (f : Layer) (e : ℝ) (p n s r a : ℕ) (z : ℝ) :=
  if r = 0 then 0 else e * f p n s (r-1) a z

def mix (f : Layer) (e : ℝ) (p n s r a : ℕ) (z : ℝ) :=
  f p n s r a z + front f e p n s r a z

theorem mix_zero (f : Layer) (e : ℝ) (p n s a : ℕ) (z : ℝ) :
    mix f e p n s 0 a z = f p n s 0 a z := by simp [mix,front]

theorem mix_succ (f : Layer) (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    mix f e p n s (r+1) a z = f p n s (r+1) a z + e*f p n s r a z := by
  simp [mix,front]

theorem lift_mark (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    HasDerivAt (mix main e p n s r a) (mix marked e p n s r a z) z := by
  cases r with
  | zero =>
    rw [show mix main e p n s 0 a = main p n s 0 a from
      funext (mix_zero _ _ _ _ _ _),mix_zero]
    exact mark_deriv _ _ _ _ _ _
  | succ r =>
    rw [show mix main e p n s (r+1) a =
      fun x => main p n s (r+1) a x + e * main p n s r a x from
        funext (mix_succ _ _ _ _ _ _ _),mix_succ]
    exact (mark_deriv _ _ _ _ _ _).add ((mark_deriv _ _ _ _ _ _).const_mul e)

theorem corrected (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    mix singles e p n s r a z = (r:ℝ) * mix main e p n s r a z -
      2*z*mix marked e p n s r a z - front main e p n s r a z := by
  cases r with
  | zero => simp [mix,front,singles]
  | succ r =>
    simp only [mix_succ,singles,front,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
      Nat.cast_succ]
    ring

theorem mix_shorten (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    mix marked e p n (s+1) (r+1) a z - mix marked e p n (s+1) (r+1) (a+p) z =
      mix singles e p n s r (a+p) z := by
  rw [mix_succ,mix_succ]
  cases r with
  | zero => simp [mix_zero,singles_zero,marked]
  | succ r =>
    rw [mix_succ]
    linarith only [shorten p n s (r+1) a z,
      congrArg (fun t : ℝ => e*t) (shorten p n s r a z)]

end Patterns.Weighted.AxisFlow
