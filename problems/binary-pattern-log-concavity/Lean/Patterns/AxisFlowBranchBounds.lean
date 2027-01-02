import Patterns.AxisFlowBranchPhysical

/-!
# Separation in physical units

The lower bound for the difference is half
the positive real gap. The smaller root has
modulus at most the square root of the ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem ellipse_sub (p : ℕ) (x z t : ℝ) (U V : ℂ) :
    ellipseRoot p x z t U-ellipseRoot p x z t V=ellipseRoot p x z t (U-V) := by
  rw [ellipseRoot,ellipseRoot,ellipseRoot,← sub_mul,← sub_div]

theorem PhysicalPair.gap (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2) :
    Density.gap p z x/2 ≤ ‖U-V‖ := by
  have hh := (h.rotated hp hx hu hz ht).gap
  rw [ellipse_sub,ellipse_root_norm hp hx hu hz,
    le_div_iff₀ (wave_root_pos hp hx hu hz)] at hh
  rw [branch_gap_eq hp hx hu hz]
  exact (by ring : (1+waveRatio (Density.share p x z))*Density.root p z x/2 =
    (1+waveRatio (Density.share p x z))/2*Density.root p z x).trans_le hh

theorem PhysicalPair.separated (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2) :
    Density.root p z x/2 ≤ ‖U-V‖ := by
  apply le_trans _ (h.gap hp hx hu hz ht)
  have hq := (h.rotated hp hx hu hz ht).pos
  rw [branch_gap_eq hp hx hu hz]
  linarith only [mul_pos hq (wave_root_pos hp hx hu hz)]

theorem PhysicalPair.small (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2)
    (he : 1/4 ≤ Density.share p x z) :
    ‖V‖ ≤ 4/5*Density.root p z x := by
  have hm := (h.rotated hp hx hu hz ht).norms.2.1
  have hf := (Density.share_bounds hp hx hu hz).1
  have hl : waveRatio (Density.share p x z) ≤ 3/5 := by
    rw [waveRatio,div_le_iff₀ (by positivity)]
    linarith only [he]
  rw [ellipse_root_norm hp hx hu hz] at hm
  rw [← div_le_iff₀ (wave_root_pos hp hx hu hz)]
  apply le_of_sq_le_sq _ (by norm_num)
  exact hm.trans (hl.trans (by norm_num))

end Patterns.Weighted.AxisFlow
