import Patterns.AxisFlowBranchGap

/-!
# Ordering the physical roots after a common rotation

First order the physical roots by their norms.
The phase change and division by the positive
real root preserve this order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

structure PhysicalPair (p : ℕ) (x z t : ℝ) (U V : ℂ) : Prop where
  lin : arcStep p (arcPoint x t) = U+V
  prod : (z:ℂ)*arcPoint x t^p = -(U*V)
  order : ‖V‖ ≤ ‖U‖

theorem physical_roots (p : ℕ) (x z t : ℝ) :
    ∃ U V, PhysicalPair p x z t U V := by
  obtain ⟨A,B,ha,hb,_⟩ := phase_pair (arcStep p (arcPoint x t)) ((z:ℂ)*arcPoint x t^p)
  rcases le_total ‖B‖ ‖A‖ with hh|hh
  · exact ⟨A,B,ha,hb,hh⟩
  exact ⟨B,A,by rw [add_comm]; exact ha,by rw [mul_comm B]; exact hb,hh⟩

theorem PhysicalPair.bound (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) : ‖U‖ ≤ Density.root p z x :=
  (wave_budget hp hx hu hz (arc_norm hx.le t)).root_bound h.lin h.prod

theorem PhysicalPair.rotated (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2) :
    BranchPair (waveRatio (Density.share p x z)) (ellipseStep p x t)
      (ellipseRoot p x z t U) (ellipseRoot p x z t V) := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  obtain ⟨hq,hr⟩ := wave_ratio_range he hf
  have hd := wave_root_pos hp hx hu hz
  refine ⟨hq,hr,branch_sector hp hx hu ht,?_,?_,?_,?_⟩
  · rw [← ellipse_mono hp hx hu hz,h.lin,ellipseRoot,ellipseRoot]
    ring
  · rw [← ellipse_dimer hp hx hu hz t,h.prod,ellipseRoot,ellipseRoot]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  · rw [ellipse_root_norm hp hx hu hz,ellipse_root_norm hp hx hu hz]
    exact div_le_div_of_nonneg_right h.order hd.le
  rw [ellipse_root_norm hp hx hu hz,div_le_one hd]
  exact h.bound hp hx hu hz

theorem branch_gap_eq (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    Density.gap p z x = (1+waveRatio (Density.share p x z))*Density.root p z x := by
  have hh : Density.gap p z x = Density.root p z x-waveSmall p z x := by
    unfold Density.root waveSmall
    ring
  rw [hh,wave_real_ratio hp hx hu hz]
  ring

end Patterns.Weighted.AxisFlow
