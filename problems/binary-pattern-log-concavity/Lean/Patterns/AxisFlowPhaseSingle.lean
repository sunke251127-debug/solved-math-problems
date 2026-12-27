import Patterns.AxisFlowPhaseMoment
import Patterns.AxisFlowPhaseControl
import Patterns.AxisFlowWaveCircle

/-!
# A centered ordinary tile

The phase remainder is averaged using the true
finite geometric weights. The linear term sums to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def phaseShort (p : ℕ) (x t : ℝ) :=
  arcStep p (arcPoint x t)/(Density.words p x:ℂ)*phaseUnit (-(1+Density.mean p x)*t)

theorem phase_arc_power (x t : ℝ) (j : ℕ) :
    arcPoint x t^j = (↑(x^j):ℂ)*phaseUnit ((j:ℝ)*t) := by
  change ((x:ℂ)*phaseUnit t)^j = _
  rw [mul_pow,phase_power,Complex.ofReal_pow]

theorem phase_short_mass (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    phaseShort p x t*(Density.words p x:ℂ) =
      ∑ j ∈ range p, phaseUnit (phaseLength p x j*t)*(↑(x^(j+1)):ℂ) := by
  have hw := Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne'
  rw [phaseShort,mul_right_comm,div_mul_cancel₀ _ hw,arcStep,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [phase_arc_power,mul_assoc,phase_shift,Nat.cast_add_one,phaseLength,sub_eq_add_neg,mul_comm]

def phaseRem (u t : ℝ) := phaseUnit (u*t)-1-Complex.I*↑(u*t)

theorem phase_short_diff (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (phaseShort p x t-1)*(Density.words p x:ℂ) =
      ∑ j ∈ range p, phaseRem (phaseLength p x j) t*(↑(x^(j+1)):ℂ) := by
  have hs : (∑ j ∈ range p, (↑(x^(j+1)):ℂ)) = Density.words p x :=
    by exact_mod_cast phase_sum hx hu p
  have ht : (∑ j ∈ range p, (phaseLength p x j:ℂ)*(↑(x^(j+1)):ℂ)) = 0 :=
    by exact_mod_cast phase_center_sum hp hx hu
  have hl (j : ℕ) : Complex.I*↑(phaseLength p x j*t)*(↑(x^(j+1)):ℂ) =
      (Complex.I*t)*((phaseLength p x j:ℂ)*(↑(x^(j+1)):ℂ)) := by
    rw [Complex.ofReal_mul]
    ring
  rw [sub_mul,phase_short_mass hp hx hu,one_mul]
  simp only [phaseRem,sub_mul,one_mul,hl,sum_sub_distrib,hs,← mul_sum,ht,mul_zero,sub_zero]

theorem phase_short_control (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    PhaseControl (phaseShort p x t) t (Density.variance p x) := by
  have hw := Density.words_pos hp hx hu
  constructor
  · rw [phaseShort,norm_mul,phase_norm_one,mul_one,norm_div,Complex.norm_of_nonneg hw.le,
      div_le_one hw]
    exact wave_steps_norm p hu (arc_norm hx.le t)
  apply le_of_mul_le_mul_right _ hw
  rw [← Complex.norm_of_nonneg hw.le,← norm_mul,phase_short_diff hp hx hu,
    Complex.norm_of_nonneg hw.le,div_mul_eq_mul_div,mul_assoc,
    ← phase_square_sum hp hx hu,mul_sum,sum_div]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_of_nonneg (pow_pos hx _).le,phaseRem]
  linarith only [mul_le_mul_of_nonneg_right (phase_quad (phaseLength p x j*t))
    (pow_pos hx (j+1)).le]

end Patterns.Weighted.AxisFlow
