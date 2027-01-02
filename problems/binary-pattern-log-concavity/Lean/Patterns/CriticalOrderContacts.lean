import Patterns.CriticalOrderBand
import Patterns.IntegerSearchMinimum

/-!
# A finite test at the root and a uniform conclusion on its right

The search at the single weight t finds every possible contact of
the band when the band is valid. Checking the right-hand signs at
just those contacts decides whether the first failure diverges.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J N : ℕ} {t : ℝ} {c : Center}

theorem band_contact (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∈ LongPattern.window P K J) (hi : c.k ≤ J)
    (hf : ∃ᶠ z in 𝓝[>] t, fails P K c z) : contact P K c t := by
  obtain ⟨z,hz,hzt⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have hz' : 0 ≤ z := (ht.trans hzt).le
  have hs := (c.row_transfer c.k hz' ht).2 hz.2.1
  have h := (window_iff hp hk hj ht.le).mp hv c hz.1 hi hs
  refine ⟨hz.1,hs,(h.eq_of_not_lt ?_).symm⟩
  intro hg
  have hl := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hs) hg
  obtain ⟨w,hw,hw'⟩ := (hf.and_eventually (hl.filter_mono nhdsWithin_le_nhds)).exists
  exact hw.2.2.asymm hw'

theorem search_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) :
    NoFixed P K J t ↔
      ∀ c ∈ IntegerSearch.search P K J t t, 0 < c.row t c.k →
        reference P K t ≤ c.gap t ∧
        (c.gap t = reference P K t → ∀ᶠ z in 𝓝[>] t, ¬fails P K c z) := by
  constructor
  · intro h c hc hs
    obtain ⟨hf,hi,_⟩ := IntegerSearch.in_scope hc
    exact ⟨h.passes ht.le hf hi c.n c.hn hs,fun _ => h c hi⟩
  intro h c hi
  have hv : t ∈ LongPattern.window P K J := (IntegerSearch.threshold hp hk hj ht.le le_rfl).mpr
    fun d hd hs => (h d hd hs).1
  by_contra hf
  obtain ⟨hc,hs,hg⟩ := band_contact hp hk hj ht hv hi hf
  have hm : c ∈ IntegerSearch.search P K J t t :=
    IntegerSearch.preserve hp hk ht.le le_rfl le_rfl hv.2.1 ⟨hc,hi,hs,hg⟩
  exact hf ((h c hm hs).2 hg)

theorem long_failures (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (J : ℕ) :
    ∃ M, ∀ᶠ z in 𝓝[>] t, ∀ c : Center, c.k ≤ J → fails P K c z → M ≤ c.n → Target P K c := by
  let s := LastShift.columns P K J (bound J (t+1))
  have hs : s.Finite := (LastShift.column_count _ _ _ _).1
  have hh : ∀ᶠ x in around t, ∀ c ∈ s, trial c x.1 x.2 < reference P K x.1 → Target P K c :=
    (eventually_all_finite hs).mpr fun _ hc => separates hp hk ht hc.1
  obtain ⟨M,hM⟩ := Joint.rectangle (p:=fun z n =>
    ∀ c ∈ s, trial c z n < reference P K z → Target P K c) hh
  refine ⟨M,?_⟩
  filter_upwards [hM.filter_mono nhdsWithin_le_nhds,within one_pos t]
    with z hh' hz' c hi hc hn
  have hz₀ : 0 ≤ z := zero_le_one.trans (ht.trans hz'.1.le)
  have hm : resize c 1 le_rfl ∈ s :=
    ⟨hc.1,hi,LongPattern.below (c:=c) hp hk hz₀ hz'.2 hc.1 hi hc.2.1 hc.2.2.le,rfl⟩
  have hv := hh' c.n hn _ hm hc.2.2
  exact ⟨hv.base,hv.start,hv.length,hv.score⟩

theorem NoFixed.restrict (h : NoFixed P K J t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 1 ≤ t) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c : Center, c.k ≤ J → fails P K c z → Target P K c ∧ N ≤ c.n := by
  obtain ⟨M,hM⟩ := long_failures hp hk ht J
  filter_upwards [h.safe hp hk (max N M),hM] with z hz hh c hi hc
  have hl := (hz c hi hc).le
  exact ⟨hh c hi hc ((le_max_right _ _).trans hl),(le_max_left _ _).trans hl⟩

end Patterns.Weighted.CriticalOrder
