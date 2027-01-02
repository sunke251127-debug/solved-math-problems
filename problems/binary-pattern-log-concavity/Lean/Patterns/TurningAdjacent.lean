import Patterns.TurningFraction

/-!
# Exact adjacent comparison without a singular denominator

Subtract the values at u and u/(1+u). After removing their positive
difference, the result extends to first(z) + u B(z,u), with
B(z,0) = 2 second(z). The comparison with the column limit has
the same first term and only one copy of the second.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Filter Topology

variable (f : Fraction) {t : ℝ}

def first (z : ℝ) := f.step.val z 0
def second (z : ℝ) := f.step.step.val z 0

def oneCoeff (x : Point) : ℝ := f.step.step.val x.1 x.2

def twoCoeff (x : Point) : ℝ :=
  (1+1/(1+x.2))*second f x.1 +
    (1+x.2)*f.step.step.step.val x.1 x.2 -
    f.step.step.step.val x.1 (nextInv x.2) / (1+x.2)^2

def test (B : Point → ℝ) (x : Point) : ℝ := first f x.1 + x.2 * B x

theorem one_zero (t : ℝ) : oneCoeff f (origin t) = second f t := rfl

theorem two_zero (t : ℝ) : twoCoeff f (origin t) = 2*second f t := by
  simp only [twoCoeff,origin,next_zero,add_zero,one_pow,div_one]
  ring

theorem regular_one (h : atPair t 0 f.bot ≠ 0) : Regular t (oneCoeff f) :=
  regular_plain _ (f.step.step_nonzero (f.step_nonzero h))

theorem regular_two (h : atPair t 0 f.bot ≠ 0) : Regular t (twoCoeff f) := by
  have h₂ := f.step.step_nonzero (f.step_nonzero h)
  have h₃ := f.step.step.step_nonzero h₂
  have hu := (Regular.const (t:=t) 1).add Regular.snd
  have hn : 1 + (origin t).2 ≠ 0 := by simp [origin]
  exact ((((Regular.const 1).add ((Regular.const 1).div hu hn)).mul
    (regular_zero _ h₂)).add (hu.mul (regular_plain _ h₃))).sub
    ((regular_shift _ h₃).div (hu.pow 2) (pow_ne_zero 2 hn))

theorem regular_test (h : atPair t 0 f.bot ≠ 0) {B : Point → ℝ}
    (hb : Regular t B) : Regular t (test f B) :=
  (regular_zero _ (f.step_nonzero h)).add (Regular.snd.mul hb)

theorem one_exact (h : atPair t 0 f.bot ≠ 0) :
    ∀ᶠ x in 𝓝 (origin t), f.val x.1 x.2 - f.val x.1 0 =
      x.2 * test f (oneCoeff f) x := by
  filter_upwards [step_local Regular.snd rfl f h,
    step_local Regular.snd rfl f.step (f.step_nonzero h)] with x hx h₁
  rw [hx,sub_eq_iff_eq_add.mp h₁,add_comm]
  rfl

private theorem third_exact {v : Point → ℝ} (hv : Regular t v) (hv₀ : v (origin t) = 0)
    (h : atPair t 0 f.bot ≠ 0) :
    ∀ᶠ x in 𝓝 (origin t), f.val x.1 (v x) = f.val x.1 0 +
      v x * first f x.1 + (v x)^2 * second f x.1 +
      (v x)^3 * f.step.step.step.val x.1 (v x) := by
  filter_upwards [step_local hv hv₀ f h,step_local hv hv₀ f.step (f.step_nonzero h),
    step_local hv hv₀ f.step.step (f.step.step_nonzero (f.step_nonzero h))]
    with x hx h₁ h₂
  unfold first second
  linear_combination hx + v x * h₁ + (v x)^2 * h₂

theorem two_exact (h : atPair t 0 f.bot ≠ 0) :
    ∀ᶠ x in 𝓝 (origin t), f.val x.1 x.2 - f.val x.1 (nextInv x.2) =
      (x.2-nextInv x.2) * test f (twoCoeff f) x := by
  have hn : ∀ᶠ x in 𝓝 (origin t), 1+x.2 ≠ 0 :=
    ((Regular.const 1).add Regular.snd).continuous.eventually_ne (by simp [origin])
  filter_upwards [third_exact f Regular.snd rfl h,
    third_exact f regular_next next_zero h,hn] with x hx hy hz
  rw [hx,hy]
  unfold test twoCoeff nextInv
  field_simp
  ring

end Patterns.Weighted.Turning
