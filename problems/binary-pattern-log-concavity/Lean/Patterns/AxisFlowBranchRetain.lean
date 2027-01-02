import Patterns.AxisFlowBranchMinor

/-!
# One branch up to width times angle two

The leading branch is now defined by the physical
modulus. Its labeling may differ from the one in
the central logarithmic expansion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem SaddlePoint.branch_retain (h : SaddlePoint c z x) (hr : h.range)
    (hl : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖h.atAngle d w m t-frameRead w m d c z x t A B‖ ≤ branchCost c := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hd := hh.separated (show 0 < c.p from c.hp) hx hu h.weight hl
  have hv := hh.small (show 0 < c.p from c.hp) hx hu h.weight hl he
  have hn := sub_ne_zero.mp (norm_pos_iff.mp
    ((half_pos (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight)).trans_le hd))
  have hm := h.mass_pos c.k
  apply le_of_mul_le_mul_left _ hm
  rw [← Complex.norm_of_nonneg hm.le,← norm_mul,mul_sub,atAngle,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne'),← h.frame_branch,← sub_mul,
    norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg hm.le,h.factored d hh.lin hh.prod hn,
    second_ratio,phaseLeading,add_sub_cancel_left,mul_comm (waveMass _ _ _ _)]
  rw [norm_sub_rev] at hd
  exact h.branch_cost hr d m w (arc_norm hx.le t) hv hd

theorem PhasePair.by_modulus (h : PhasePair p x (Density.share p x z) t A B)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    PhysicalPair p x z t (phaseNative p x z t A) (phaseNative p x z t B) ∨
    PhysicalPair p x z t (phaseNative p x z t B) (phaseNative p x z t A) := by
  obtain ⟨hs,ht⟩ := h.physical hp hx hu hz
  rcases le_total ‖phaseNative p x z t B‖ ‖phaseNative p x z t A‖ with hh|hh
  · exact .inl ⟨hs,ht,hh⟩
  exact .inr ⟨by rw [add_comm]; exact hs,
    by rw [mul_comm (phaseNative _ _ _ _ B)]; exact ht,hh⟩

end Patterns.Weighted.AxisFlow
