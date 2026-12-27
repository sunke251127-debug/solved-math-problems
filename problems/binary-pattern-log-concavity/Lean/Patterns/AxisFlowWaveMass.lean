import Patterns.AxisFlowWaveMotion
import Patterns.AxisFlowWaveSplit

/-!
# A real normalization at adjacent scores

The majorant at each next score is obtained by
multiplication by the same positive scale. The
three neighboring bounds therefore have the same
factor after centering.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveMass (c : Center) (z x : ℝ) (i : ℕ) :=
  ‖arcFree (i+degreeShift c) (offset c) x‖*
    waveCeiling (Density.root c.p z x) (boundary c) (i+rowShift c)

theorem wave_mass_next (c : Center) (z : ℝ) (hx : 0 < x) (hu : x < 1) (i : ℕ) :
    waveMass c z x (i+1) = Density.base c.p z x*waveMass c z x i := by
  unfold waveMass waveCeiling Density.base
  rw [show i+1+degreeShift c=i+degreeShift c+1 by omega,
    show i+1+rowShift c=i+rowShift c+1 by omega,wave_free_next,norm_mul,wave_g_real,
    Complex.norm_of_nonneg (Density.geom_pos hx hu).le,pow_succ]
  ring

theorem SaddlePoint.mass_pos (h : SaddlePoint c z x) (i : ℕ) : 0 < waveMass c z x i := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hb := wave_root_pos (p:=c.p) c.hp hx hu h.weight
  have hn : (1:ℂ)-(x:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
  apply mul_pos _ (wave_ceiling_pos hb _ _)
  rw [norm_pos_iff,arcFree]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))
    (one_div_ne_zero (pow_ne_zero _ hn))

def WaveMode.growth (m : WaveMode) (k : ℕ) : ℝ :=
  match m with
  | .count => 1
  | .move => 24*((k:ℝ)+3)^2
  | .rate => 38*((k:ℝ)+3)

theorem WaveMode.growth_pos (m : WaveMode) (k : ℕ) : 0 < m.growth k := by
  cases m <;> simp only [growth] <;> positivity

end Patterns.Weighted.AxisFlow
