import Patterns.TurningRates
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# A rectangle of strict two-way comparisons

The same positive rectangle works for every pair of points, so the
sign information applies to arbitrarily close consecutive lengths.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Filter Topology Set

variable {t a b d : ℝ} {F : Point → ℝ}

theorem rectangle {p : Point → Prop} (h : ∀ᶠ x in 𝓝 (origin t), p x) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Icc t (t+d), ∀ u ∈ Icc 0 d, p (z,u) := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,half_pos hε,?_⟩
  intro z hz u hu
  apply hp
  rw [origin,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hz.1),sub_zero,abs_of_nonneg hu.1]
  constructor
  · linarith only [hε,hz.2]
  · linarith only [hε,hu.2]

structure Patch (t d : ℝ) (F : Point → ℝ) : Prop where
  pos : 0 < d
  zero : F (origin t) = 0
  cont : ∀ z ∈ Icc t (t+d), ∀ u ∈ Icc 0 d, ContinuousAt F (z,u)
  down : ∀ u ∈ Icc 0 d, StrictAntiOn (fun z => F (z,u)) (Icc t (t+d))
  up : ∀ z ∈ Icc t (t+d), StrictMonoOn (fun u => F (z,u)) (Icc 0 d)

theorem Crossing.patch (h : Crossing t a b F) : ∃ d, Patch t d F := by
  obtain ⟨r,s,hr,hs,he⟩ := h.slopes
  have ha := hr.eventually_lt_const (neg_neg_of_pos h.a_pos)
  have hb := hs.eventually_const_lt h.b_pos
  have hm := ha.and (hb.and he)
  rw [show diagonal t = (origin t,origin t) from rfl,nhds_prod_eq] at hm
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp hm
  obtain ⟨d,hd,hd'⟩ := rectangle (h.near.and (hp.and hq))
  refine ⟨d,hd,h.root,fun z hz u hu => (hd' z hz u hu).1,?_,?_⟩
  · intro u hu z hz w hw hzw
    obtain ⟨hr,_,hs⟩ := hpq (hd' w hw u hu).2.1 (hd' z hz u hu).2.2
    apply sub_neg.mp
    rw [show F (w,u) - F (z,u) =
      (w-z)*r ((w,u),(z,u)) + (u-u)*s ((w,u),(z,u)) from hs,sub_self,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hzw) hr
  intro z hz u hu v hv huv
  obtain ⟨_,hs,he⟩ := hpq (hd' z hz v hv).2.1 (hd' z hz u hu).2.2
  apply sub_pos.mp
  rw [show F (z,v) - F (z,u) =
    (z-z)*r ((z,v),(z,u)) + (v-u)*s ((z,v),(z,u)) from he,sub_self,zero_mul,zero_add]
  exact mul_pos (sub_pos.mpr huv) hs

namespace Patch

theorem at_zero (h : Patch t d F) : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,h.pos.le⟩

theorem at_start (h : Patch t d F) : t ∈ Icc t (t+d) :=
  ⟨le_rfl,le_add_of_nonneg_right h.pos.le⟩

theorem positive (h : Patch t d F) {u : ℝ} (hu : u ∈ Ioc 0 d) : 0 < F (t,u) := by
  have hl : F (t,0) < F (t,u) :=
    h.up t h.at_start h.at_zero (Ioc_subset_Icc_self hu) hu.1
  exact h.zero.symm.trans_lt hl

theorem negative (h : Patch t d F) {z : ℝ} (hz : z ∈ Ioc t (t+d)) : F (z,0) < 0 := by
  have hl : F (z,0) < F (t,0) :=
    h.down 0 h.at_zero h.at_start (Ioc_subset_Icc_self hz) hz.1
  exact hl.trans_eq h.zero

theorem right_negative (h : Patch t d F) {z : ℝ} (hz : z ∈ Ioc t (t+d)) :
    ∀ᶠ u in 𝓝 (0:ℝ), F (z,u) < 0 := by
  have hh : ContinuousAt (fun u => F (z,u)) 0 :=
    (h.cont z (Ioc_subset_Icc_self hz) 0 h.at_zero).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  exact hh.eventually (gt_mem_nhds (h.negative hz))

theorem root_exists (h : Patch t d F) {u : ℝ} (hu : u ∈ Ioc 0 d)
    (he : F (t+d,u) < 0) :
    ∃ z ∈ Ioo t (t+d), F (z,u) = 0 := by
  have hc : ContinuousOn (fun z => F (z,u)) (Icc t (t+d)) := by
    intro z hz
    have hh : ContinuousAt (fun z => F (z,u)) z :=
      (h.cont z hz u (Ioc_subset_Icc_self hu)).tendsto.comp
        (show Tendsto (fun w => (w,u)) (𝓝 z) (𝓝 (z,u)) from
          tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact hh.continuousWithinAt
  obtain ⟨z,hz,hg⟩ := intermediate_value_Icc' h.at_start.2 hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨he.le,(h.positive hu).le⟩)
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,hg⟩
  · rintro rfl
    exact (h.positive hu).ne' hg
  · rintro rfl
    exact he.ne hg

end Patch
end Patterns.Weighted.Turning
