import Patterns.RatioAxis

/-!
# Exactly when the set of all violating centers is finite

A violating center must have made contact earlier. Conversely,
above a finite first-order root each sufficiently large length
has a violating center at the first retained odd score.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Filter Set

variable {P K J : ℕ} {c : Center} {z : ℝ}

theorem contact_before (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hf : fails P K c z) : ∃ t ∈ Ioo 1 z, contact P K c t := by
  have hl : 1 < z := lt_of_not_ge fun h =>
    hf.2.2.not_ge (unit_strict hp hk ⟨hz,h⟩ c hf.1 hf.2.1).le
  have hs (t : ℝ) (ht : 1 ≤ t) : 0 < c.row t c.k :=
    (c.row_transfer c.k hz (zero_lt_one.trans_le ht)).2 hf.2.1
  have h₁ := unit_strict hp hk (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    c hf.1 (hs _ le_rfl)
  have hc : ContinuousOn (fun t => c.gap t - reference P K t) (Icc 1 z) :=
    fun t ht => ((c.gap_continuousAt (hs t ht.1)).sub
      (reference_continuousAt P K (zero_le_one.trans ht.1))).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hl.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨(sub_neg.mpr hf.2.2).le,(sub_pos.mpr h₁).le⟩)
  have ht' := sub_eq_zero.mp he
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,hf.1,hs t ht.1,ht'⟩
  · intro h
    subst t
    exact h₁.ne ht'.symm
  intro h
  subst t
  exact hf.2.2.ne ht'

theorem violation_subset : violations P K J ⊆ weak P K J := by
  rintro c ⟨hi,z,hz,hf⟩
  exact ⟨hf.1,hi,z,hz,hf.2.1,hf.2.2.le⟩

theorem project (hp : 1 ≤ P) (hk : 1 ≤ K) :
    weak P K J = Prod.snd '' pairs P K J := by
  ext c
  constructor
  · rintro ⟨hc,hi,z,hz,hb,hg⟩
    rcases hg.eq_or_lt with h|h
    · exact ⟨(z,c),⟨hz,hi,hc,hb,h⟩,rfl⟩
    obtain ⟨t,ht,he⟩ := contact_before hp hk hz (c:=c) ⟨hc,hb,h⟩
    exact ⟨(t,c),⟨zero_le_one.trans ht.1.le,hi,he⟩,rfl⟩
  rintro ⟨⟨z,d⟩,⟨hz,hi,hc⟩,rfl⟩
  exact ⟨hc.1,hi,z,hz,hc.2.1,hc.2.2.le⟩

theorem length_escape (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (he : firstCoeff P (firstOddAtLeast K) z < 0) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ violations P K J, c.n = n ∧ c.k = firstOddAtLeast K ∧
      fails P K c z := by
  let w := Family.shortest P hp z hz
  have hf := negative_failure hp hz he w rfl rfl rfl rfl
  filter_upwards [hf,eventually_ge_atTop 1] with n h hn
  let c := Center.ofFamily w n (firstOddAtLeast K) hn (firstOddAtLeast_pos _ hk)
  have hc : fails P K c z := ⟨⟨le_rfl,le_firstOddAtLeast K⟩,h.1,h.2⟩
  exact ⟨c,⟨hj,z,hz,hc⟩,rfl,rfl,hc⟩

theorem finite_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (violations P K J).Finite ↔ firstOddAtLeast K ≤ P := by
  refine ⟨fun hf => ?_,fun h => (all_weights hp hk h J).subset violation_subset⟩
  by_contra! h
  have ho := firstOddAtLeast_pos K hk
  obtain ⟨w,⟨hw,he⟩,_⟩ := (root_iff hp ho).mpr h
  have hz : 0 ≤ w+1 := by positivity
  have hs := length_escape hp hk hj hz ((coeff_sign hp ho hw he hz).2.mpr (lt_add_one w))
  obtain ⟨N,hN⟩ := (hf.image Center.n).bddAbove
  obtain ⟨n,⟨c,hc,hn,_,_⟩,hl⟩ := (hs.and (eventually_gt_atTop N)).exists
  exact hl.not_ge (hN ⟨c,hc,hn⟩)

theorem pairs_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (pairs P K J).Finite ↔ firstOddAtLeast K ≤ P := by
  refine ⟨fun hf => ?_,fun h => pair_bound hp hk (all_weights hp hk h J)⟩
  have hw : (weak P K J).Finite := by rw [project hp hk]; exact hf.image _
  exact (finite_iff hp hk hj).mp (hw.subset violation_subset)

end Patterns.Weighted.Ratio
