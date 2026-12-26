import Patterns.CriticalOrderGlobal
import Patterns.LocalScoreSide

/-!
# From a high-score estimate to all lengths and all scores

The exclusion is needed at just one valid weight, from its right.
A score bound already implies a joint bound on scores and patterns.
The alternative is a sequence of competitors with unbounded score.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern LocalAxis Filter Topology Set

variable {P K J : ℕ} {c : Center} {t U : ℝ}

def Limited (P K : ℕ) (t : ℝ) :=
  ∃ J : ℕ, ∀ᶠ z in 𝓝[>] t, ∀ d, fails P K d z → d.k ≤ J

theorem limited_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) :
    Limited P K t ↔ Turning.Bounded P K t := by
  constructor
  · rintro ⟨J,hJ⟩
    refine ⟨max (bound J (t+1)) J,?_⟩
    filter_upwards [hJ,within one_pos t] with z hz hu d hd
    have hi := hz d hd
    have hl := below hp hk (ht.trans hu.1).le hu.2 hd.1 hi hd.2.1 hd.2.2.le
    exact ⟨hl.le.trans (le_max_left _ _),hi.trans (le_max_right _ _)⟩
  rintro ⟨B,hB⟩
  exact ⟨B,hB.mono fun _ hz _ hd => (hz _ hd).2⟩

theorem by_scores (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (hu : t < U)
    (he : escapes P K t) (hs : ScoreTail P K U) (hi : Separated P K t) :
    Turning.Bounded P K t := by
  have ht' := zero_lt_one.trans_le ht
  have hv : t ∈ valid P K := by
    by_contra hx
    exact (fixed_first_of_failure hp hk ht' hx).bounded he
  obtain ⟨J,hJ⟩ := hs.exclude hp ht' hv hi
  apply (limited_iff hp hk ht').mp
  refine ⟨J,?_⟩
  filter_upwards [hJ.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hu] with z hz hh d hd
  exact le_of_not_gt fun hl => hz ⟨ht.trans hh.1.le,hh.2.le⟩ d hl hd

namespace Switches

variable (h : Switches P K c t)

theorem better (hk : 1 ≤ K) (he : escapes P K t) (J : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ d : Center, d.fits P K → 0 < d.row z d.k →
      d.gap z < h.winningValue z → J < d.k := by
  filter_upwards [h.every hk he (le_max_left _ J)] with z r d hd hs hg
  exact lt_of_not_ge fun hl => hg.not_ge
    (r.least.2 ⟨d,hd,hl.trans (le_max_right _ _),hs,rfl⟩)

theorem no_cover (hk : 1 ≤ K) (he : escapes P K t) (hr : ¬RightCover P K t) (J : ℕ) :
    ∃ᶠ z in 𝓝[>] t, ∃ d, fails P K d z ∧ J < d.k ∧ d.gap z < h.winningValue z := by
  intro hh
  apply hr
  apply (h.cover_iff hk he).mpr
  filter_upwards [hh,h.right,h.better hk he J] with z hz hn hb
  refine ⟨h.global_member hn,?_⟩
  rintro _ ⟨d,hf,hs,rfl⟩
  refine le_of_not_gt fun hl => hz ?_
  exact ⟨d,⟨hf,hs,hl.trans (h.improvement hn)⟩,hb d hf hs hl,hl⟩

theorem shortest (hk : 1 ≤ K) (he : escapes P K t) (hb : Turning.Bounded P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ d, firstFails P K d z ↔ Target P K d ∧ d.n = h.firstLengthAt z := by
  filter_upwards [(h.failures_iff hk he).mp hb,h.right] with z hz hn d
  constructor
  · rintro ⟨hf,hm⟩
    obtain ⟨hd,hl⟩ := (hz d).mp hf
    have ht := h.target.resize _ (h.start.trans_le (h.first_large hn))
    exact ⟨hd,(hm _ ((hz _).mpr ⟨ht,le_rfl⟩)).antisymm hl⟩
  rintro ⟨hd,hl⟩
  exact ⟨(hz d).mpr ⟨hd,hl.ge⟩,fun e hf => hl.trans_le ((hz e).mp hf).2⟩

/-- All four statements use the same right interval. -/
structure Complete (z : ℝ) : Prop where
  failures : ∀ d, fails P K d z ↔ Target P K d ∧ h.firstLengthAt z ≤ d.n
  first : ∀ d, firstFails P K d z ↔ Target P K d ∧ d.n = h.firstLengthAt z
  least : IsLeast (values P K z) (h.winningValue z)
  winners : ∀ d, optimizer P K d z ↔ Target P K d ∧ h.Chosen z d.n

theorem complete (hk : 1 ≤ K) (he : escapes P K t) (hb : Turning.Bounded P K t) :
    ∀ᶠ z in 𝓝[>] t, h.Complete z := by
  filter_upwards [(h.failures_iff hk he).mp hb,h.shortest hk he hb,
    h.global_least hk he hb.cover,(h.winners_iff hk he hb.cover).mp (hb.winners he)]
    with z hf hx hl ho
  exact ⟨hf,hx,hl,ho⟩

end Switches

theorem classification (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : Target P K c) (ht : 0 < t)
    (hr : firstCoeff P (firstOddAtLeast K) t = 0) (hu : t < U)
    (hs : ScoreTail P K U) (hi : Improvement P K t) :
    stable P K t ∨ ∃ h : Switches P K c t, escapes P K t ∧ ∀ᶠ z in 𝓝[>] t, h.Complete z := by
  refine (root_dichotomy hp hk ht hr).imp_right fun he => ?_
  have hb := by_scores hp hk (root_ge_one hp hk ht hr) hu he hs ((separated_iff hp ht).mpr hi)
  obtain ⟨h⟩ := (of_escapes he _).switches hp hk le_rfl hc ht hr
  exact ⟨h,he,h.complete hk he hb⟩

end Patterns.Weighted.CriticalOrder
