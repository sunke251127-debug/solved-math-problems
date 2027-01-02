import Patterns.ContactSmooth

/-!
# Locating all short and intermediate contacts

Under the contact and restoration hypotheses of the interval reduction,
every finite tie with p below 55 at a valid activity must already have
p at most 24 and small tilt. Away from the possible corner, the original
left derivative test suffices: this activity is the greatest element of
the initial segment and of the entire validity set.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

variable {P K : ℕ} {t u : ℝ} {c : Center} {d : Contacts P K}
  (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K) (hr : Restoration d)

include hp hu hk hr in
theorem contact.short (hc : contact P K c t) (hv : t ∈ valid P K) (hs : c.p < 55) :
    Axis.short P K c ∧ d.tilt c t < 6 ∧ Drops (c.diff P K) t := by
  have h₁ := hc.above_one (by omega) hk hv.1
  have hw : t ∈ window P K := ⟨valid_subset_cap (by omega) hk hv,h₁.le⟩
  have hl := valid_subset_longer (by omega) hk (by omega) hv
  have hh : c.three := by
    by_contra h
    exact (c.strict_of_not_three hv.1 (hp.trans hc.1.1) h).ne' hc.2.2
  have he : c.diff P K t = 0 := sub_eq_zero.mpr hc.2.2
  have hm : c.p ≤ 24 := by
    by_contra! h
    exact (hr.middle c hc.1 h (by omega) hh t hw hl).ne' he
  have hs' : Axis.short P K c := ⟨hc.1,hm,hh⟩
  have ht : d.tilt c t < 6 := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · exact (d.edge c hs' t hw h.symm).ne' he
    · exact (hr.high c hs' t hw hl h).ne' he
  exact ⟨hs',ht,d.drops c hs' t hw ht he⟩

include hp hk in
theorem segment_end (hd : downward P K c t) (hv : t ∈ valid P K)
    (hs : Axis.short P K c) (ht : d.tilt c t < 6) :
    IsGreatest d.segment t ∧ IsGreatest (valid P K) t := by
  have h₁ := hd.1.above_one (by omega) hk hv.1
  have hw : t ∈ window P K := ⟨valid_subset_cap (by omega) hk hv,h₁.le⟩
  have hg : IsGreatest d.segment t := by
    refine ⟨d.contains hp hk hv,?_⟩
    intro z hz
    by_contra! h
    have hl := (d.continuous c hs t hw).eventually (gt_mem_nhds ht)
    have hz' : ∀ᶠ y in 𝓝 t, y < z := gt_mem_nhds h
    obtain ⟨y,hy,hl',hyz,hyt⟩ := (hd.fails_right.and
      ((hl.filter_mono nhdsWithin_le_nhds).and
        ((hz'.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    have hs' := (d.segment_initial hp hk).down (hv.1.trans (show t < y from hyt).le)
      (show y < z from hyz).le hz
    rcases hs'.2 c hs with h'|h'
    · exact (show d.tilt c y < 6 from hl').not_ge h'
    · exact hy.2.2.not_ge (sub_nonneg.mp h')
  exact ⟨hg,hv,fun _ hx => hg.2 (d.contains hp hk hx)⟩

include hp hu hk hr

theorem contact.location (hc : contact P K c t) (hv : t ∈ valid P K) (hs : c.p < 55)
    (hn : ¬corner P K t) :
    c.p ≤ 24 ∧ Joint.downward P K c t ∧ IsGreatest d.segment t ∧ IsGreatest (valid P K) t := by
  obtain ⟨ha,hb,hd⟩ := hc.short hp hu hk hr hv hs
  have h := hc.downward (zero_lt_one.trans (hc.above_one (by omega) hk hv.1)) hn hd
  exact ⟨ha.2.1,h,segment_end hp hk h hv ha hb⟩

theorem strict_before_end (hv : t ∈ valid P K) (hu' : u ∈ valid P K) (ht : t < u)
    (hn : ¬corner P K t) (hc : c.fits P K) (hs : c.p < 55) (hi : 0 < c.row t c.k) :
    reference P K t < c.gap t := by
  refine ((valid_iff (by omega) hk hv.1).mp hv c hc hi).lt_of_ne ?_
  intro he
  have hg : contact P K c t := ⟨hc,hi,he.symm⟩
  exact ht.not_ge ((hg.location hp hu hk hr hv hs hn).2.2.2.2 hu')

end Patterns.Weighted.Joint
