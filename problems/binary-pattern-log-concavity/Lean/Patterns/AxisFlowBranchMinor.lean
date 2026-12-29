import Patterns.AxisFlowBranchTurn
import Patterns.AxisFlowTrackEnd

/-!
# A bound for the smaller branch that can be integrated

Retain an extra factor of the score on the left.
This pays for the length of the interval in the
standardized variable.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem branch_fall (hk : 278 ≤ k) :
    10^13*400*((k:ℝ)+3)^4*(4/5)^(k-2) ≤ 1 := by
  have hl : (278:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 10^13*400*(4/5:ℝ) ≤ 10^12*76*((k:ℝ)+3) := by
    linarith only [hl]
  rw [show k-2=k-3+1 by omega,pow_succ (4/5:ℝ) (k-3)]
  linarith only [wave_fifth hk,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ((k:ℝ)+3)^4*(4/5)^(k-3) by positivity)]

def branchCost (c : Center) := (1:ℝ)/(10^13*((c.k:ℝ)+3))

theorem branch_cost_pos (c : Center) : 0 < branchCost c := by
  unfold branchCost
  positivity

theorem SaddlePoint.branch_cost (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) (hn : ‖X‖ = x)
    (ha : ‖A‖ ≤ 4/5*Density.root c.p z x) (hd : Density.root c.p z x/2 ≤ ‖D‖) :
    ‖w.contribution m d c z x X D A/D‖ ≤ branchCost c*waveMass c z x c.k := by
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hv := h.mass_pos c.k
  have hm := (mul_le_of_le_one_left (norm_nonneg A) (wave_decay h.center.1.2 hn).2).trans ha
  have hh := h.second_part (A:=A) hr d m w hn (by linarith only [ha,hp]) hd
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) hm
  obtain ⟨_,hs,ht⟩ := slot_range c
  have hl : (slotsAt c:ℝ)+1 ≤ (c.k:ℝ)+3 := by exact_mod_cast (by omega : slotsAt c+1 ≤ c.k+3)
  have he := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ secondBound c z x (4/5)*waveMass c z x c.k by unfold secondBound; positivity)
  have hw : 0 < 10^13*((c.k:ℝ)+3) := by positivity
  rw [norm_div,div_le_iff₀ ((half_pos hp).trans_le hd),branchCost,
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hw]
  have hs' : ‖w.contribution m d c z x X D A‖ ≤
      2*((c.k:ℝ)+3)*(secondBound c z x (4/5)*waveMass c z x c.k) := by
    linarith only [hh,he]
  have hk := mul_le_mul_of_nonneg_right hs' hw.le
  unfold secondBound at hk
  linarith only [hk,mul_le_mul_of_nonneg_right hd hv.le,
    mul_le_mul_of_nonneg_right (branch_fall hr.2.1) (mul_pos hp hv).le]

end Patterns.Weighted.AxisFlow
