import Patterns.TurningAdjacent

/-!
# The two slopes governing an adjacent comparison

A crossing has weight slope -a and reciprocal-length slope b.
The coefficients of an exact two-point difference converge jointly,
so the same slopes control the spacing between successive roots.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Filter Topology Set

def weightPath (t z : ℝ) : Pair := ((z,0),origin t)
def lengthPath (t u : ℝ) : Pair := ((t,u),origin t)

theorem weight_tendsto (t : ℝ) :
    Tendsto (weightPath t) (𝓝[>] t) (𝓝 (diagonal t)) :=
  ((show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds
    tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

theorem length_tendsto (t : ℝ) :
    Tendsto (lengthPath t) (𝓝[>] (0:ℝ)) (𝓝 (diagonal t)) :=
  (tendsto_const_nhds.prodMk_nhds (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    nhdsWithin_le_nhds)).prodMk_nhds tendsto_const_nhds

structure Crossing (t a b : ℝ) (F : Point → ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  root : F (origin t) = 0
  near : ∀ᶠ x in 𝓝 (origin t), ContinuousAt F x
  slopes : ∃ r s : Pair → ℝ,
    Tendsto r (𝓝 (diagonal t)) (𝓝 (-a)) ∧ Tendsto s (𝓝 (diagonal t)) (𝓝 b) ∧
      ∀ᶠ p in 𝓝 (diagonal t), slopeLaw F r s p

structure Rate (f : Fraction) (t a : ℝ) : Prop where
  den : atPair t 0 f.bot ≠ 0
  zero : first f t = 0
  pos : 0 < a
  slope : Tendsto (fun z => first f z / (z-t)) (𝓝[>] t) (𝓝 (-a))

variable {t a b : ℝ} {f : Fraction} {F : Point → ℝ} {r s : Pair → ℝ}

theorem weight_slope (h : F (origin t) = 0)
    (hr : ContinuousAt r (diagonal t)) (he : ∀ᶠ p in 𝓝 (diagonal t), slopeLaw F r s p) :
    Tendsto (fun z => F (z,0) / (z-t)) (𝓝[>] t) (𝓝 (r (diagonal t))) := by
  apply (hr.tendsto.comp (weight_tendsto t)).congr'
  filter_upwards [(weight_tendsto t).eventually he,self_mem_nhdsWithin] with z hz hzt
  change r (weightPath t z) = _
  change F (z,0) - F (origin t) = (z-t)*r (weightPath t z) + (0-0)*s (weightPath t z) at hz
  rw [h,sub_zero,sub_self,zero_mul,add_zero] at hz
  exact (eq_div_iff (sub_pos.mpr (show t < z from hzt)).ne').mpr
    ((mul_comm _ _).trans hz.symm)

theorem length_slope (h : F (origin t) = 0)
    (hs : ContinuousAt s (diagonal t)) (he : ∀ᶠ p in 𝓝 (diagonal t), slopeLaw F r s p) :
    Tendsto (fun u => F (t,u) / u) (𝓝[>] (0:ℝ)) (𝓝 (s (diagonal t))) := by
  apply (hs.tendsto.comp (length_tendsto t)).congr'
  filter_upwards [(length_tendsto t).eventually he,self_mem_nhdsWithin] with u hu hu'
  change s (lengthPath t u) = _
  change F (t,u) - F (origin t) =
    (t-t)*r (lengthPath t u) + (u-0)*s (lengthPath t u) at hu
  rw [h,sub_zero,sub_self,zero_mul,zero_add,sub_zero] at hu
  exact (eq_div_iff (show 0 < u from hu').ne').mpr ((mul_comm _ _).trans hu.symm)

theorem rate_of_bound (hd : atPair t 0 f.bot ≠ 0) (he : first f t = 0)
    {d : ℝ} (hp : 0 < d)
    (h : ∀ᶠ z in 𝓝[>] t, first f z / (z-t) ≤ -d) :
    ∃ a, Rate f t a := by
  obtain ⟨r,s,hr,_,hs⟩ := (regular_zero _ (f.step_nonzero hd)).variation
  have hz : Tendsto (fun z => first f z / (z-t)) (𝓝[>] t) (𝓝 (r (diagonal t))) :=
    weight_slope he hr hs
  have ha := le_of_tendsto hz h
  refine ⟨-r (diagonal t),hd,he,neg_pos.mpr (ha.trans_lt (neg_neg_of_pos hp)),?_⟩
  rwa [neg_neg]

theorem Rate.crossing (h : Rate f t a) {B : Point → ℝ}
    (hb : Regular t B) (h₀ : B (origin t) = b) (hp : 0 < b) :
    Crossing t a b (test f B) := by
  have hg := regular_test f h.den hb
  obtain ⟨r,s,hr,hs,he⟩ := hg.variation
  have hroot : test f B (origin t) = 0 := by simp [test,origin,h.zero]
  have hz : Tendsto (fun z => test f B (z,0) / (z-t)) (𝓝[>] t) (𝓝 (-a)) := by
    simpa only [test,zero_mul,add_zero] using h.slope
  have hu : Tendsto (fun u => test f B (t,u) / u) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    rw [← h₀]
    have ht : Tendsto (fun u : ℝ => (t,u)) (𝓝[>] 0) (𝓝 (origin t)) :=
      tendsto_const_nhds.prodMk_nhds (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        nhdsWithin_le_nhds)
    apply (hb.continuous.tendsto.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change B (t,u) = _
    simp [test,h.zero,mul_div_cancel_left₀ _ (show 0 < u from hu).ne']
  have ea := tendsto_nhds_unique (weight_slope hroot hr he) hz
  have eb := tendsto_nhds_unique (length_slope hroot hs he) hu
  refine ⟨h.pos,hp,hroot,hg.near,r,s,?_,?_,he⟩
  · rw [← ea]
    exact hr
  · rw [← eb]
    exact hs

end Patterns.Weighted.Turning
