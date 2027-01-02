import Patterns.AxisFlowBranchBounds

/-!
# Undoing the common rotation

The real gap is scaled by one plus the ratio,
while the variation of the rotated gap is scaled
by one minus the ratio. Their sum is constant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem branch_turn (p : ℕ) (t : ℝ) : ‖ellipseTurn p t‖ = 1 := phase_norm_one _

theorem branch_turn_le (p : ℕ) (t : ℝ) :
    ‖ellipseTurn p t-1‖ ≤ (p:ℝ)*|t|/2 := by
  unfold ellipseTurn
  apply (phase_unit_le _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)/2)]
  exact le_of_eq (by ring)

theorem branch_undo (hg : 0 ≤ g) (hR : 0 < R) (hm : ‖W‖ = 1)
    (ht : ‖W-1‖ ≤ u) (hh : ‖X/R*W-g‖ ≤ v) :
    ‖X-↑(g*R)‖ ≤ (v+g*u)*R := by
  have he := norm_sub_le (X/R*W-g) ((g:ℂ)*(W-1))
  rw [show X/R*W-g-(g:ℂ)*(W-1) = (X-↑(g*R))/(R:ℂ)*W by
    have hd := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [Complex.ofReal_mul]
    field_simp <;> ring,
    norm_mul,hm,mul_one,norm_div,Complex.norm_of_nonneg hR.le,
    norm_mul,Complex.norm_of_nonneg hg] at he
  exact (div_le_iff₀ hR).mp (he.trans (add_le_add hh (mul_le_mul_of_nonneg_left ht hg)))

theorem PhysicalPair.near (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2) :
    ‖U-(Density.root p z x:ℂ)‖ ≤ p*|t| * Density.root p z x ∧
    ‖(U-V)-(Density.gap p z x:ℂ)‖ ≤ p*|t| * Density.root p z x := by
  have hh := h.rotated hp hx hu hz ht
  have hr := wave_root_pos hp hx hu hz
  have he := mul_le_mul_of_nonneg_left (branch_delta hp hx hu t)
    (sub_nonneg.mpr hh.lt.le)
  obtain ⟨ha,hb⟩ := hh.increase
  have hw := branch_turn p t
  have hv := branch_turn_le p t
  have hq := hh.pos
  rw [ellipse_sub] at hb
  have hy := branch_undo (X:=U) (v:=(1-waveRatio (Density.share p x z))*(p*|t|/2))
    zero_le_one hr hw hv (by rw [Complex.ofReal_one]; exact ha.trans he)
  rw [one_mul] at hy
  have hz' := branch_undo (X:=U-V) (by positivity : 0 ≤ 1+waveRatio (Density.share p x z))
    hr hw hv (hb.trans he)
  rw [branch_gap_eq hp hx hu hz]
  have hn := mul_nonneg (mul_nonneg hq.le (show 0 ≤ (p:ℝ)*|t| by positivity)) hr.le
  exact ⟨hy.trans (by linarith only [hn]),hz'.trans_eq (by ring)⟩

end Patterns.Weighted.AxisFlow
