import Patterns.AxisFlowWaveRestrict

/-!
# The worst attenuation outside a centered arc

The cutoff depends on the endpoint of the retained
arc only. Both halves of the omitted part have the
same attenuation bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem wave_dist_sq (hx : 0 < x) (t : ℝ) :
    ‖1-arcPoint x t‖^2 = 1+x^2-2*x*Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,arc_norm hx.le,one_mul,Complex.conj_re]
  rw [arcPoint,mul_comm Complex.I,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

def waveCut (x u : ℝ) := waveDecay x (arcPoint x u)

theorem wave_cut (hx : 0 < x) (hu : x < 1) (hv : 0 ≤ u)
    (hl : u ≤ |t|) (hh : |t| ≤ π) : waveDecay x (arcPoint x t) ≤ waveCut x u := by
  have he : Real.cos |t| = Real.cos t := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht,Real.cos_neg]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hv hh hl
  rw [he] at hc
  have hd : ‖1-arcPoint x u‖ ≤ ‖1-arcPoint x t‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [wave_dist_sq hx,wave_dist_sq hx]
    linarith only [mul_le_mul_of_nonneg_left hc hx.le]
  exact div_le_div_of_nonneg_left (sub_pos.mpr hu).le
    ((sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le u))) hd

def waveSlice (x u : ℝ) (n : ℕ) (F : ℂ → ℂ) : ℂ :=
  (∫ t in -u..u, F (arcPoint x t)*arcPhase n t) / ((2:ℂ)*π)

end Patterns.Weighted.AxisFlow
