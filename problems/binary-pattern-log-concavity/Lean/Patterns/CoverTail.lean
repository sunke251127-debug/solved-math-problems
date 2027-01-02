import Patterns.CoverBoxes
import Patterns.ThreeBitAll

/-!
# A common score and pattern bound at large weight

A reference with a strictly larger decay rate than the
high-score estimate immediately excludes high scores. When
P=1, K≥2 the winning finite length serves in its place. It
has a strict margin over 2/3 for every fixed odd index.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LocalAxis Filter Topology

variable {P K : ℕ}

def FinalBoxes (P K : ℕ) := ∃ B, ∀ᶠ z : ℝ in atTop, Rectangle P K B z

theorem rate_limit (hp : 1 ≤ P) (K : ℕ) :
    Tendsto (fun z : ℝ => -reference P K z / z) atTop
      (𝓝 (Ray.rate P (firstOddAtLeast K))) := by
  have ht := (Slope.corrected_limit hp K).div_atTop
    (show Tendsto (fun z : ℝ => z) atTop atTop from tendsto_id)
  let v := Ray.rate P (firstOddAtLeast K)
  have h := (tendsto_const_nhds (x:=v)).sub ht
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  change v - (reference P K z + v*z)/z = _
  field_simp
  ring

theorem high_reference (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : ThreeBit.Above P K (reference P K)) : FinalBoxes P K := by
  obtain ⟨J,hJ⟩ := h
  refine ⟨max J (Uniform.bound P K J),?_⟩
  filter_upwards [hJ,eventually_ge_atTop (0:ℝ)] with z hx hz c hc hs he
  exact outside hp hk hz hc hs he (fun hi => (he.not_gt (hx c hc hi hs)).elim)
    (le_max_left _ _) (le_max_right _ _)

theorem single (hk : 2 ≤ K) (h : ThreeBit.AllChosen K) : FinalBoxes 1 K := by
  let j := firstOddAtLeast K
  obtain ⟨d,hd⟩ := ThreeBit.exists_at (firstOddAtLeast_pos K (by omega)) (ThreeBit.best j)
  have hd' : ThreeBit.Chosen j d := hd
  let B := max (max j (Uniform.bound 1 K j)) (max d.p d.n)
  have hj : j ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hu : Uniform.bound 1 K j ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  unfold ThreeBit.AllChosen at h
  refine ⟨B,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with z he hz c hc hs hg
  refine outside le_rfl (by omega) hz hc hs hg ?_ hj hu
  intro hi
  have ho := (he d).mpr hd'
  refine ⟨d,ho.1,(le_max_left _ _).trans (le_max_right _ _),hd.2.2.2.1.trans_le hj,
    (le_max_right _ _).trans (le_max_right _ _),ho.2.1,?_⟩
  apply lt_of_le_of_ne (ho.2.2.2 ⟨c,hc,hs,rfl⟩)
  intro ht
  have hw := (he c).mp ⟨hc,hs,ht ▸ ho.2.2⟩
  unfold ThreeBit.Chosen at hw
  exact hi.ne hw.2.2.2.1.symm

theorem final_of_estimate (hp : 1 ≤ P) (hk : 1 ≤ K) (h : Recovery.Estimate P K) :
    FinalBoxes P K := by
  by_cases hu : P=1 ∧ 2 ≤ K
  · obtain ⟨rfl,hk'⟩ := hu
    exact single hk' (ThreeBit.all_of_estimate hk' h)
  apply high_reference hp hk
  apply ThreeBit.above_of_estimate (f:=reference P K) h (rate_limit hp K)
  by_cases he : P=1
  · have hl : K=1 := by omega
    rw [he,hl]
    norm_num [Recovery.edge,Ray.rate,firstOddAtLeast]
  rw [Recovery.edge,if_neg he]
  exact Ray.rate_pos hp _

end Patterns.Weighted.Cover
