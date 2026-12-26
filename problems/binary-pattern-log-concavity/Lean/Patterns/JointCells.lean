import Patterns.JointLaw
import Patterns.JointEscape

/-!
# All finite length cutoffs have algebraic subdivisions

No restrictions are imposed on the pattern lengths, orientations or
scores in the original test. The finite box is derived from the support
and visibility conditions, not supplied as an extra hypothesis.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

def strictAt (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  0 < c.row z c.k ∧ c.gap z < reference P K z

def boundedFailure (P K N : ℕ) (z : ℝ) : Prop :=
  ∃ c : Center, c.n ≤ N ∧ fails P K c z

def boundedContact (P K N : ℕ) (z : ℝ) : Prop :=
  ∃ c : Center, c.n ≤ N ∧ contact P K c z

variable (P K : ℕ) (c d : Center)

theorem support_pieces : Pieces (fun z => 0 < c.row z c.k) :=
  (Pieces.positive (rowPolynomial c c.k)).congr (fun z _ => by rw [row_value])

theorem strict_pieces : Pieces (strictAt P K c) := by
  let j := firstOddAtLeast K
  apply ((support_pieces c).both (((centerLaw c).pieces (flatLaw K)).both
    ((centerLaw c).pieces (oddLaw P j)))).congr
  intro z hz
  refine and_congr_right fun hi => ?_
  rw [Law.compare (center_den c hi) (flat_den K z),
    Law.compare (center_den c hi) (odd_den P j hz.le),
    center_value c hi,flat_value,odd_value P j hz.le]
  exact lt_min_iff.symm

theorem fails_pieces : Pieces (fails P K c) :=
  (Pieces.const (c.fits P K)).both (strict_pieces P K c)

theorem equality_pieces : Pieces (contact P K c) := by
  let j := firstOddAtLeast K
  have h := (((flatLaw K).pieces (centerLaw c)).neg.both
    ((oddLaw P j).pieces (centerLaw c)).neg)
  apply ((Pieces.const (c.fits P K)).both ((support_pieces c).both
    (h.both (strict_pieces P K c).neg))).congr
  intro z hz
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  rw [Law.compare (flat_den K z) (center_den c hi),
    Law.compare (odd_den P j hz.le) (center_den c hi),flat_value,
    odd_value P j hz.le,center_value c hi,not_lt,not_lt,← le_min_iff]
  simp only [strictAt,hi,true_and,not_lt,reference,j]
  exact le_antisymm_iff.symm

theorem comparison_pieces :
    Pieces (fun z => 0 < c.row z c.k ∧ 0 < d.row z d.k ∧ c.gap z < d.gap z) := by
  apply ((support_pieces c).both ((support_pieces d).both
    ((centerLaw c).pieces (centerLaw d)))).congr
  intro z _
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  rw [Law.compare (center_den c hi) (center_den d hj),center_value c hi,center_value d hj]

variable {P K : ℕ}

theorem bounded_failure_pieces (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    Pieces (boundedFailure P K N) := by
  apply (Pieces.any (box_finite P K N) (p:=fails P K) (fun c _ => fails_pieces P K c)).congr
  intro z _
  constructor
  · rintro ⟨d,hd,hh⟩
    exact ⟨d,hd.2.1,hh⟩
  · rintro ⟨d,hn,hd⟩
    exact ⟨d,bounded_test d hp hk hd.1 hn hd.2.1 hd.2.2.le,hd⟩

theorem bounded_contact_pieces (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    Pieces (boundedContact P K N) := by
  apply (Pieces.any (box_finite P K N) (p:=contact P K) (fun c _ => equality_pieces P K c)).congr
  intro z _
  constructor
  · rintro ⟨d,hd,hh⟩
    exact ⟨d,hd.2.1,hh⟩
  · rintro ⟨d,hn,hd⟩
    exact ⟨d,bounded_test d hp hk hd.1 hn hd.2.1 hd.2.2.le,hd⟩

theorem finite_boundary {t : ℝ} (ht : 0 < t) (hv : t ∈ valid P K)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ)
    (hf : ∃ᶠ z in 𝓝 t, boundedFailure P K N z) : IsAlgebraic ℚ t := by
  by_contra h
  have he := (bounded_failure_pieces hp hk N).near ht h
  obtain ⟨z,hz,hh⟩ := (hf.and_eventually he).exists
  obtain ⟨d,_,hd,hi,hg⟩ := hh.mp hz
  exact hg.not_ge ((valid_iff hp hk ht.le).mp hv d hd hi)

end Patterns.Weighted.Joint
