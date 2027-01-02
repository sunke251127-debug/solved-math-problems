import Patterns.CoverValue

/-!
# Continuity of the band minimum, including an active first-order root

Each fixed tuple supplies the upper inequality locally. For the
lower inequality the uniform pattern bound leaves only finitely
many columns, and the joint limit controls their unbounded lengths.
At zero the value agrees with the reference on a right neighborhood.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift Filter Topology Set

variable {P K J : ℕ} {t a : ℝ}

theorem below (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (ha : a < minimum P K J t) :
    ∀ᶠ z in 𝓝 t, a < minimum P K J z := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  let B := Uniform.bound P K J
  have he : ∀ᶠ z in 𝓝 t, ∀ c ∈ columns P K J B, ∀ n : ℕ, 1 ≤ n →
      0 < counts c z n c.k → b < trial c z n :=
    (eventually_all_finite (column_count P K J B).1).mpr fun _ hc =>
      column hp hk hj ht hb' hc.1 hc.2.1
  have hr := (reference_continuousAt P K ht.le).tendsto.eventually_const_lt
    (hb'.trans_le (le_reference hp hk hj ht.le))
  filter_upwards [lt_mem_nhds ht,he,hr] with z hz hu hi
  have hz' : 0 ≤ z := le_of_lt hz
  refine hb.trans_le ((glb hp hk hj hz').2 ?_)
  rintro _ ⟨c,hc,hk',hs,rfl⟩
  rcases lt_or_ge c.p B with hl|hl
  · exact (hu (resize c 1 le_rfl) ⟨hc,hk',hl,rfl⟩ c.n c.hn hs).le
  exact hi.le.trans (Uniform.excluded hp hk hz' hc hk' hl hs).le

theorem above (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (ha : minimum P K J t < a) :
    ∀ᶠ z in 𝓝 t, minimum P K J z < a := by
  have hh : ∃ y ∈ scores P K J t, y < a := by
    by_contra he
    exact ha.not_ge ((glb hp hk hj ht.le).2 fun y hy =>
      le_of_not_gt fun hl => he ⟨y,hy,hl⟩)
  obtain ⟨_,⟨c,hc,hi,hb,rfl⟩,hl⟩ := hh
  filter_upwards [lt_mem_nhds ht,(c.gap_continuousAt hb).tendsto.eventually_lt_const hl]
    with z hz he
  have hs := (c.row_transfer c.k ht.le (show 0 < z from hz)).2 hb
  exact lt_of_le_of_lt ((glb hp hk hj (le_of_lt hz)).1 ⟨c,hc,hi,hs,rfl⟩) he

theorem on_unit (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : t ∈ Icc (0:ℝ) 1) : minimum P K J t = reference P K t :=
  (glb hp hk hj ht.1).unique (valid_subset hp hk hj (unit_valid hp hk ht)).2

theorem positive (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) : ContinuousAt (minimum P K J) t :=
  tendsto_order.2 ⟨fun _ h => below hp hk hj ht h,fun _ h => above hp hk hj ht h⟩

theorem band_continuous (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ContinuousOn (minimum P K J) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  rcases ht'.eq_or_lt with rfl|h
  · rw [ContinuousWithinAt,on_unit hp hk hj ⟨le_rfl,zero_le_one⟩]
    apply (reference_continuousAt P K (le_refl 0)).continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with z hz hu
    exact (on_unit hp hk hj ⟨hz,(show z < 1 from hu).le⟩).symm
  exact (positive hp hk hj h).continuousWithinAt

end Patterns.Weighted.Cover
