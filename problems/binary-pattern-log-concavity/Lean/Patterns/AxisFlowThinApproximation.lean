import Patterns.AxisFlowThinCost

/-!
# Finite bounds for both true coefficients

Divide all errors by the same positive truncated
mass. The Gaussian and the opposite branch have
independent error coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinCost (g y : ℝ) := 5/1000*(1+g)+1005/1000*y

theorem thin_cost (he : 1/2 ≤ bellHeight e) (hf : bellHeight e ≤ 1)
    (hg : 0 ≤ g) (hy : 0 ≤ y) (hc : Continuous f)
    (hh : ∀ u, 0 ≤ u → u ≤ 10 → |f u-bellTarget q g e u| ≤ thinError g y e u)
    (ha : |M-(∫ u in (0:ℝ)..10, f u)| ≤ 2/10^8*(1+g+y)) :
    |M-thinMass e*(g-q)| ≤ thinMass e*thinCost g y := by
  have hd := thin_integral_diff he hg hy hc hh
  have hu := thin_mass_floor he
  apply (abs_sub_le _ (∫ u in (0:ℝ)..10, f u) _).trans
  apply (add_le_add ha ((abs_sub_le _ (∫ u in (0:ℝ)..10, bellTarget q g e u) _).trans
    (add_le_add hd (thin_endpoint he hf hg q)))).trans
  rw [thinCost]
  linarith only [hu,hg,hy,mul_le_mul_of_nonneg_right hu hg,
    mul_le_mul_of_nonneg_right hu hy]

theorem SaddlePoint.thin_approx (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (d : ArcSide) :
    let e := Density.share c.p x z
    let g := Density.profile c.p x z
    let y := thinPower (slotsAt c) e
    |π*(h.full d .count).mid-thinMass e| ≤ thinMass e*thinCost 0 y ∧
    |π*(2*(h.full d .count).curv)-thinMass e*g| ≤
      thinMass e*thinCost g (4*slotsAt c*y) := by
  have hn := h.bell_threshold hr hk
  have hy := thin_pos (slotsAt c) (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  have hg : 0 ≤ Density.profile c.p x z := by rw [← h.drift_profile]; positivity
  obtain ⟨ha,hb⟩ := h.thin_central hr hk d
  obtain ⟨he,hf⟩ := h.height_range
  constructor
  · have hi := thin_cost he hf (g:=0) le_rfl hy.le
      (h.track_continuous (by omega) d .mid .count) (q:= -1)
      (fun _ hu hl => (h.thin_point hr hn hu hl d).1) ha
    simpa only [sub_neg_eq_add,zero_add,mul_one] using hi
  have hs : Continuous (fun u => 2*h.track d .curv .count u) :=
    continuous_const.mul (h.track_continuous (by omega) d .curv .count)
  have hj := thin_cost he hf hg
    (show 0 ≤ 4*(slotsAt c:ℝ)*thinPower (slotsAt c) (Density.share c.p x z) by positivity)
    hs (q:=0) (fun _ hu hl => (h.thin_point hr hn hu hl d).2) hb
  simpa only [sub_zero] using hj

end Patterns.Weighted.AxisFlow
