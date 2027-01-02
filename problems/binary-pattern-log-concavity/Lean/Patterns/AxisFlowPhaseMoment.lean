import Patterns.AxisFlowCentralDistance

/-!
# The exact second centered moment of an ordinary tile

A finite telescoping sum charges the far endpoint
by the square of the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x y z t u v w q g l e L R : ℝ}

theorem phase_sum (hx : 0 < x) (hu : x < 1) (p : ℕ) :
    (∑ j ∈ range p, x^(j+1)) = Density.words p x := by
  simpa only [zero_add,pow_zero,one_mul] using words_sum hx hu p 0

theorem phase_first (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, ((j:ℝ)+1)*x^(j+1)) = (1+Density.mean p x)*Density.words p x := by
  rw [geo_first hp hx hu,phase_sum hx hu]

theorem phase_second_step (p : ℕ) (x : ℝ) :
    (∑ j ∈ range p, ((j:ℝ)+1)^2*x^(j+1))*(1-x) =
      2*(∑ j ∈ range p, ((j:ℝ)+1)*x^(j+1)) -
        (∑ j ∈ range p, x^(j+1)) - (p:ℝ)^2*x^(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,add_mul,ih,sum_range_succ,sum_range_succ,Nat.cast_succ,
      pow_succ x (p+1)]
    ring

theorem phase_second (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, ((j:ℝ)+1)^2*x^(j+1)) =
      (Density.variance p x+(1+Density.mean p x)^2)*Density.words p x := by
  apply mul_right_cancel₀ (sub_pos.mpr hu).ne'
  rw [phase_second_step,phase_first hp hx hu,phase_sum hx hu,pow_succ x p]
  have hr := sub_pos.mpr hu
  have ht := sub_pos.mpr (pow_lt_one₀ hx.le hu hp.ne')
  unfold Density.mean Density.variance Density.words Density.geom
  field_simp
  ring

def phaseLength (p : ℕ) (x : ℝ) (j : ℕ) := ((j:ℝ)+1)-(1+Density.mean p x)

theorem phase_center_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, phaseLength p x j*x^(j+1)) = 0 := by
  simp only [phaseLength,sub_mul,sum_sub_distrib,← mul_sum,phase_sum hx hu,
    phase_first hp hx hu,sub_self]

theorem phase_square_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, (phaseLength p x j)^2*x^(j+1)) =
      Density.variance p x*Density.words p x := by
  have he (j : ℕ) : (phaseLength p x j)^2*x^(j+1) =
      ((j:ℝ)+1)^2*x^(j+1)-2*(1+Density.mean p x)*(((j:ℝ)+1)*x^(j+1))+
        (1+Density.mean p x)^2*x^(j+1) := by
    unfold phaseLength
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,phase_sum hx hu,
    phase_first hp hx hu,phase_second hp hx hu]
  ring

end Patterns.Weighted.AxisFlow
