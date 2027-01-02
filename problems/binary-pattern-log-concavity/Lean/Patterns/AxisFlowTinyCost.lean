import Patterns.AxisFlowTinySwitch

/-!
# The scaled error of the second difference

Use the large height only for the absolute error
from the root and the constant term. The fourth
order error scales with the leading term itself.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def tinyCost (u : ℝ) := 1/50+3/100*u^2+u^4/1500

theorem tiny_cost (hh : 100 ≤ H) (hy : 0 ≤ y) (hs : 34*y ≤ 3*u)
    (ha : R*a ≤ 2*u^2/3) (he : R*y^2 = H*u^2) :
    R*(4*a+y^4/12)+2 ≤ H*tinyCost u := by
  have hm : 0 ≤ H := by linarith only [hh]
  have hn := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
    (mul_nonneg hm (sq_nonneg u))
  have ht : R*y^4 = H*u^2*y^2 := by
    rw [← he]
    ring
  unfold tinyCost
  linarith only [ha,hh,hn,ht,mul_le_mul_of_nonneg_right hh (sq_nonneg u),
    sq_nonneg u,mul_nonneg hm (show 0 ≤ u^4 by positivity)]

def tinyKernel (c : Center) (z x t : ℝ) (A : ℂ) :=
  frameClock c.p x z t*pulseChange (slotsAt c) (1+1/10^12) (A*phaseUnit (speed c.p z x*t))

theorem CompactScan.tiny_kernel (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8) (hn : ‖A‖ ≤ 1) (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) :
    ‖tinyKernel c z x (u/waveSD c z x) A-↑(Density.profile c.p x z*u^2:ℝ)‖ ≤
      Density.profile c.p x z*tinyCost u := by
  obtain ⟨ht,hs,_,he⟩ := h.data.central_scale hu (by linarith only [hl])
  have hr := (slots_pos c).le
  have hp : 0 < c.p := c.hp
  have hy := tiny_speed hp h.small h.center.1.1 hx h.data.weight h.upper.le
  have hj := h.data.profile_angle u
  have hb := tiny_change hr (by norm_num : (0:ℝ) ≤ 1+1/10^12) (by norm_num)
    hn (speed c.p z x*(u/waveSD c z x))
  rw [hj,← neg_mul] at hb
  apply hb.trans
  refine tiny_cost (h.tiny_height hx) (mul_nonneg (zero_le_one.trans h.data.speed_lower) ht) ?_ ?_ hj
  · linarith only [mul_le_mul_of_nonneg_right hy ht,hs]
  linarith only [mul_le_mul_of_nonneg_left ha hr,he]

theorem tiny_factor (c : Center) (z x t : ℝ) (A B : ℂ) :
    pulseBranch c z x (1+1/10^12) t A B =
      A^(slotsAt c-1)*tinyAmp c z x t A B*tinyKernel c z x t A := by
  rw [pulseBranch,tiny_amp_eq,tinyKernel]
  ring

end Patterns.Weighted.AxisFlow
