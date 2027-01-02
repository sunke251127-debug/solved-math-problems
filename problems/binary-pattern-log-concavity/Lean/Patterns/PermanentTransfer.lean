import Patterns.PermanentClassification
import Patterns.RecoveryTransfer

/-!
# The exact extra input for removing the score ceiling

The estimate for simultaneous escape of weight and score is
kept separate. With j≤P, strict separation after any score
cutoff already implies strict separation after score fourteen.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Recovery Filter Set

variable {P K J : ℕ}

def High (P K J : ℕ) :=
  ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → J < c.k → 0 < c.row z c.k →
    reference P K z < c.gap z

def Outside (P K : ℕ) :=
  ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → 0 < c.row z c.k →
    ¬Listed P K c → reference P K z < c.gap z

theorem High.no_escape (h : High P K J) : ¬Escape P K := by
  rintro ⟨z,c,hz,hk,he⟩
  obtain ⟨i,h₁,h₂⟩ := ((hz.eventually h).and (hk.eventually (eventually_gt_atTop J))).exists
  exact (he i).2.2.not_gt (h₁ _ (he i).1 h₂ (he i).2.1)

theorem escape_iff : (∃ J, High P K J) ↔ ¬Escape P K := by
  refine ⟨fun ⟨_,h⟩ => High.no_escape h,fun h => ?_⟩
  by_contra hn
  have he (i : ℕ) : ∃ (z : ℝ) (c : Center), (i:ℝ) ≤ z ∧ i < c.k ∧
      c.fits P K ∧ 0 < c.row z c.k ∧ c.gap z ≤ reference P K z := by
    by_contra hh
    apply hn
    refine ⟨i,?_⟩
    unfold High
    filter_upwards [eventually_ge_atTop (i:ℝ)] with z hz c hc hi hb
    exact lt_of_not_ge fun hl => hh ⟨z,c,hz,hi,hc,hb,hl⟩
  choose z c hc using he
  have hz : Tendsto z atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun i => (hc i).1) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun i => (c i).k) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun i => (hc i).2.1.le) tendsto_id
  exact h ⟨z,c,hz,hi,fun i => (hc i).2.2⟩

theorem outside_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    Outside P K ↔ ¬Escape P K := by
  rw [← escape_iff]
  constructor
  · intro h
    refine ⟨14,?_⟩
    unfold Outside at h
    unfold High
    filter_upwards [h] with z hz c hc hi hb
    exact hz c hc hb fun hm => (show 14 < c.k from hi).not_ge (Nat.le_of_lt_succ hm.scores.2)
  rintro ⟨J,hJ⟩
  unfold High at hJ
  unfold Outside
  filter_upwards [hJ,outside hp hk hj J] with z hs hl c hc hb hn
  rcases le_or_gt c.k J with hi|hi
  · exact hl c hc hi hb hn
  exact hs c hc hi hb

theorem fourteen (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    High P K 14 ↔ ∃ J, High P K J := by
  refine ⟨fun h => ⟨_,h⟩,fun h => ?_⟩
  have ho := (outside_iff hp hk hj).mpr (escape_iff.mp h)
  unfold Outside at ho
  unfold High
  filter_upwards [ho] with z he c hc hi hb
  exact he c hc hb fun hm => hi.not_ge (Nat.le_of_lt_succ hm.scores.2)

theorem all_scores (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P)
    (ho : Outside P K) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, fails P K c z ↔ Listed P K c := by
  have hu : ∀ᶠ z : ℝ in atTop, ∀ c ∈ {c | Listed P K c}, fails P K c z :=
    (eventually_all_finite (finite hp hk hj)).mpr fun _ h => Listed.eventually h
  unfold Outside at ho
  filter_upwards [ho,hu] with z h g c
  refine ⟨fun hf => ?_,g c⟩
  by_contra hn
  exact hf.2.2.asymm (h c hf.1 hf.2.1 hn)

theorem all_of_estimate (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P)
    (hs : Estimate P K) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, fails P K c z ↔ Listed P K c :=
  all_scores hp hk hj ((outside_iff hp hk hj).mpr (no_escape hp hk hj hs))

end Patterns.Weighted.Permanent
