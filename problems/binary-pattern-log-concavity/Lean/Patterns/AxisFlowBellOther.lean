import Patterns.AxisFlowBellLinear

/-!
# Tracking the second root near its negative real value

The labeling comes from distance to one.
The estimate holds for every positive share,
including the case of a persistent second root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.bell_near (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A-1‖ ≤ 2/3*((waveSD c z x*t)^2/(slotsAt c:ℝ)) := by
  apply (h.central_pair hk ht hh).1.trans_eq
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem SaddlePoint.bell_other (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hl : (c.p:ℝ)*t ≤ 1) (hu : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖B+(waveRatio (Density.share c.p x z):ℂ)‖ ≤ 4*((c.p:ℝ)*t) := by
  have hd := h.bell_linear hr ht hl
  rw [hh.lin] at hd
  have he : B+(waveRatio (Density.share c.p x z):ℂ) =
      (A+B-↑(1-waveRatio (Density.share c.p x z)))-(A-1) := by
    push_cast
    ring
  have hv : ((c.p:ℝ)*t)^2 ≤ (c.p:ℝ)*t := by
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) hl
  rw [he]
  apply (norm_sub_le _ _).trans
  linarith only [hd,h.bell_near hr.2.1 hu hh,h.bell_spread hr t,hv]

theorem bell_remove (hx : 0 ≤ x) (hv : 0 ≤ v) (hq : q ≤ 1)
    (hn : 3/4 ≤ ‖B-1‖) (hb : ‖B+(q:ℂ)‖ ≤ 4*x)
    (hh : ‖A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ)‖ ≤ 2*x*((1+q)*v)) :
    ‖A-1+↑(v/2:ℝ)‖ ≤ 8*x*v := by
  have he : (A-1+↑(v/2:ℝ))*(1-B) =
      (A+B+ -(A*B)-1+↑((1+q)*v/2:ℝ))-(↑(v/2:ℝ):ℂ)*(B+(q:ℂ)) := by
    push_cast
    ring
  apply le_of_mul_le_mul_right _ (by norm_num : 0 < (3:ℝ)/4)
  rw [norm_sub_rev] at hn
  apply (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
  rw [← norm_mul,he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ v/2)]
  linarith only [hh,mul_le_mul_of_nonneg_left hb hv,mul_le_mul_of_nonneg_right hq (mul_nonneg hx hv)]

end Patterns.Weighted.AxisFlow
