import Patterns.AxisFlowSlopeCentral

/-!
# Third raw moment of the bounded geometric step

The first difference of consecutive cubes reduces
the sum to the first two moments and a single last
power. This avoids differentiating a moving center.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_step (p : ℕ) (x : ℝ) :
    (∑ j ∈ range p, ((j:ℝ)+1)^3*x^(j+1))*(1-x) =
      3*(∑ j ∈ range p, ((j:ℝ)+1)^2*x^(j+1))-
      3*(∑ j ∈ range p, ((j:ℝ)+1)*x^(j+1))+
      (∑ j ∈ range p, x^(j+1))-(p:ℝ)^3*x^(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,add_mul,ih,sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_succ,
      pow_succ x (p+1)]
    ring

theorem cubic_last (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    Density.geom (x^p)*Density.words p x*(1-x) = x^(p+1) := by
  have hh := sub_pos.mpr (pow_lt_one₀ hx.le hu hp.ne')
  have ht := sub_pos.mpr hu
  rw [Density.geom,Density.words,pow_succ]
  field_simp <;> ring

theorem cubic_raw (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, ((j:ℝ)+1)^3*x^(j+1)) =
      ((1+Density.geom x)*(3*(Density.variance p x+(1+Density.mean p x)^2)-
        3*(1+Density.mean p x)+1)-(p:ℝ)^3*Density.geom (x^p))*Density.words p x := by
  apply mul_right_cancel₀ (sub_pos.mpr hu).ne'
  rw [cubic_step,phase_second hp hx hu,phase_first hp hx hu,phase_sum hx hu,
    ← cubic_last hp hx hu]
  have he : (1+Density.geom x)*(1-x) = 1 := by
    have ht := sub_pos.mpr hu
    rw [Density.geom]
    field_simp <;> ring
  linear_combination
    -((3*(Density.variance p x+(1+Density.mean p x)^2)-
      3*(1+Density.mean p x)+1)*Density.words p x) * he

end Patterns.Weighted.AxisFlow
