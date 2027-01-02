import Patterns.AxisFlowWaveRow
import Patterns.AxisFlowSaddleRate

/-!
# The ordinary weight and its first moment

Two telescoping identities convert the finite
sums into rational functions. At the positive
radius their ratio recovers the truncated mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Density

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem arc_step_mul (p : ℕ) (X : ℂ) :
    arcStep p X*(1-X) = X*(1-X^p) := by
  induction p with
  | zero => simp [arcStep]
  | succ p ih =>
    unfold arcStep at *
    rw [sum_range_succ,add_mul,ih,pow_succ X p]
    ring

theorem arc_cost_mul (p : ℕ) (X : ℂ) :
    arcCost p X*(1-X) = arcStep p X-p*X^(p+1) := by
  induction p with
  | zero => simp [arcCost,arcStep]
  | succ p ih =>
    unfold arcCost arcStep at *
    rw [sum_range_succ,sum_range_succ,add_mul,ih,pow_succ X (p+1)]
    push_cast
    ring

theorem arc_step_real (p : ℕ) (x : ℝ) (hu : x < 1) :
    arcStep p x = (Density.words p x:ℂ) := by
  have hx : (1:ℂ)-x ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
  simp only [Density.words,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow]
  rw [eq_div_iff hx,arc_step_mul]

theorem moment_ordinary (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (1+Density.mean p x)*Density.words p x*(1-x) = Density.words p x-p*x^(p+1) := by
  have hw := sub_pos.mpr hu
  have ht := sub_pos.mpr (pow_lt_one₀ hx.le hu hp.ne')
  unfold Density.mean Density.geom Density.words
  rw [pow_succ]
  field_simp <;> ring

theorem arc_cost_real (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    arcCost p x = (↑((1+Density.mean p x)*Density.words p x):ℂ) := by
  have hn : (1:ℂ)-x ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
  apply mul_right_cancel₀ hn
  rw [arc_cost_mul,arc_step_real p x hu]
  simpa only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_one,Complex.ofReal_pow] using
      congrArg Complex.ofReal (moment_ordinary hp hx hu).symm

end Patterns.Weighted.AxisFlow
