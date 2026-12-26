import Patterns.AxisPrefix

/-!
# The global reduction for the remaining starting parameters

In the range 2 ≤ P ≤ 24, the contacts and the two restoration estimates
yield equation (1) of 25-axis.md. A separate input about the long extras
then gives the interval count and the exact clipping formula (3).

All comparisons apply to the original finite-word counts. The analytic
and interval proofs of the input estimates are outside this file.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set

variable {P K : ℕ} {z u v B : ℝ}

/-- The short-row tilt is only needed above six. The middle comparison
and the high-tilt comparison are used only where the long family passes. -/
structure Restoration (d : Contacts P K) : Prop where
  high : ∀ c, short P K c → ∀ z ∈ window P K, z ∈ longer P K →
    6 < d.tilt c z → 0 < c.diff P K z
  middle : ∀ c : Center, c.fits P K → 25 ≤ c.p → c.p ≤ 54 → c.three →
    ∀ z ∈ window P K, z ∈ longer P K → 0 < c.diff P K z

/-- The long family needs to be understood only up to the cap. -/
def LongAlternative (P K : ℕ) : Prop :=
  cap P K ⊆ longer P K ∨
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ z ∈ cap P K, z ∈ longer P K ↔ z ≤ u ∨ v ≤ z

namespace Contacts

variable (d : Contacts P K) (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K)
    (hr : Restoration d)

include hp hu hk hr

/-- The factorization retains the same P in both references. -/
theorem factor : valid P K = d.segment ∩ longer P K := by
  ext z
  refine ⟨fun hv => ⟨d.contains hp hk hv,valid_subset_longer (by omega) hk (by omega) hv⟩,?_⟩
  rintro ⟨hb,hl⟩
  rcases le_or_gt z 1 with h1|h1
  · exact unit_valid (by omega) hk ⟨hl.1,h1⟩
  have hw : z ∈ window P K := ⟨hb.1,h1.le⟩
  refine (split_iff hp (by omega) hk).mpr ⟨hb.1,hl,?_⟩
  intro c hc he ht
  rcases le_or_gt 25 c.p with hm|hm
  · exact (hr.middle c hc hm he ht z hw hl).le
  have hs : short P K c := ⟨hc,by omega,ht⟩
  rcases hb.2 c hs with h|h
  · rcases h.eq_or_lt with h|h
    · exact (d.edge c hs z hw h.symm).le
    · exact (hr.high c hs z hw hl h).le
  · exact h

/-- Below the long-family threshold only one interval remains. -/
theorem single (hl : cap P K ⊆ longer P K) : Initial (valid P K) := by
  rw [d.factor hp hu hk hr, inter_eq_left.mpr (show d.segment ⊆ longer P K from
    fun _ hx => hl hx.1)]
  exact d.segment_initial hp hk

/-- A finite B below v gives an empty second interval. At equality it is
the singleton {v}. No endpoint is omitted by taking an open neighborhood. -/
theorem clip (hv0 : 0 ≤ v) (hl : ∀ z ∈ cap P K, z ∈ longer P K ↔ z ≤ u ∨ v ≤ z)
    (he : d.segment = Icc 0 B) :
    valid P K = Icc 0 (min B u) ∪ Icc v B := by
  rw [d.factor hp hu hk hr]
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    have hb : z ∈ Icc 0 B := he ▸ hz
    rcases (hl z hz.1).mp hz' with h|h
    · exact .inl ⟨hb.1,le_min hb.2 h⟩
    · exact .inr ⟨h,hb.2⟩
  · rintro (⟨hz,hb⟩|⟨hv,hb⟩)
    · have h : z ∈ d.segment := he.symm ▸ (show z ∈ Icc 0 B from ⟨hz,(le_min_iff.mp hb).1⟩)
      exact ⟨h,(hl z h.1).mpr (.inl ((le_min_iff.mp hb).2))⟩
    · have h : z ∈ d.segment := he.symm ▸ (show z ∈ Icc 0 B from ⟨hv0.trans hv,hb⟩)
      exact ⟨h,(hl z h.1).mpr (.inr hv)⟩

/-- In the unbounded case the full set is the long subfamily. -/
theorem unbounded (he : d.segment = Ici 0) : valid P K = longer P K := by
  rw [d.factor hp hu hk hr, he]
  apply inter_eq_right.mpr
  exact fun _ hz => hz.1

/-- A later successful activity forces all earlier activities into the
initial segment. Two alternating failures would therefore have to come
from the long family itself. -/
theorem two_intervals (hl : LongAlternative P K) : AtMostTwo (valid P K) := by
  rcases hl with hl|⟨u,v,_,_,hl⟩
  · exact .inl (d.single hp hu hk hr hl)
  have hp' : 1 ≤ P := by omega
  rw [shape_iff (valid_closed hp' hk) (fun _ hx => hx.1) (unit_valid hp' hk)]
  rw [d.factor hp hu hk hr]
  rintro ⟨a,b,c,e,ha,hab,hbc,hce,hfa,hb,hfc,he⟩
  have hi := d.segment_initial hp hk
  have hsa := hi.down ha hab.le hb.1
  have hsc := hi.down (ha.trans (hab.trans hbc).le) hce.le he.1
  rcases (hl b hb.1.1).mp hb.2 with h|h
  · exact hfa ⟨hsa,(hl a hsa.1).mpr (.inl (hab.le.trans h))⟩
  · exact hfc ⟨hsc,(hl c hsc.1).mpr (.inr (h.trans hbc.le))⟩

end Contacts
end Patterns.Weighted.Axis
