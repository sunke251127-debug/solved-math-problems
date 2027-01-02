import Patterns.RecoveryDecision

/-!
# What could still prevent strict recovery at unbounded scores?

An obstruction must send both the actual score and the weight
to infinity, and it must have normalized deficit at least the
reference slope in the limit. The selection does not assume that
the infimum over all words is attained.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint Filter

variable {P K : ℕ}

def StrictTail (P K : ℕ) :=
  ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → 0 < c.row z c.k →
    reference P K z < c.gap z

def Escape (P K : ℕ) :=
  ∃ (z : ℕ → ℝ) (c : ℕ → Center), Tendsto z atTop atTop ∧
    Tendsto (fun i => (c i).k) atTop atTop ∧
    ∀ i, (c i).fits P K ∧ 0 < (c i).row (z i) (c i).k ∧
      (c i).gap (z i) ≤ reference P K (z i)

theorem escaped_scores (hp : 1 ≤ P) (hk : 1 ≤ K) (hg : Good P K)
    {z : ℕ → ℝ} {c : ℕ → Center} (hz : Tendsto z atTop atTop)
    (h : ∀ i, (c i).fits P K ∧ 0 < (c i).row (z i) (c i).k ∧
      (c i).gap (z i) ≤ reference P K (z i)) :
    Tendsto (fun i => (c i).k) atTop atTop := by
  refine tendsto_atTop.2 fun J => ?_
  filter_upwards [hz.eventually (strict hp hk hg J)] with i he
  exact le_of_not_gt fun hi => (h i).2.2.not_gt (he _ (h i).1 hi.le (h i).2.1)

theorem strict_tail_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    StrictTail P K ↔ Good P K ∧ ¬Escape P K := by
  constructor
  · intro h
    unfold StrictTail at h
    constructor
    · by_contra hn
      obtain ⟨c,_,hc⟩ := witness hp hk hn
      obtain ⟨_,hs,he⟩ := (h.and hc).exists
      exact he.2.2.asymm (hs c he.1 he.2.1)
    rintro ⟨z,c,hz,_,he⟩
    obtain ⟨i,hi⟩ := (hz.eventually h).exists
    exact (he i).2.2.not_gt (hi _ (he i).1 (he i).2.1)
  rintro ⟨hg,hn⟩
  by_contra hh
  have hf : ∃ᶠ z : ℝ in atTop, ¬(∀ c : Center, c.fits P K → 0 < c.row z c.k →
      reference P K z < c.gap z) := by
    rw [Filter.Frequently]
    exact fun hv => hh (hv.mono fun _ hu => not_not.mp hu)
  have he (i : ℕ) : ∃ (z : ℝ) (c : Center), (i:ℝ) ≤ z ∧ c.fits P K ∧ 0 < c.row z c.k ∧
      c.gap z ≤ reference P K z := by
    obtain ⟨z,hz,hi⟩ := (hf.and_eventually (eventually_ge_atTop (i:ℝ))).exists
    push Not at hz
    obtain ⟨c,hc,hb,ht⟩ := hz
    exact ⟨z,c,hi,hc,hb,ht⟩
  choose z c h using he
  have hz : Tendsto z atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun i => (h i).1) tendsto_natCast_atTop_atTop
  exact hn ⟨z,c,hz,escaped_scores hp hk hg (c:=c) hz (fun i => (h i).2),fun i => (h i).2⟩

theorem valid_of_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : StrictTail P K) :
    ∀ᶠ z : ℝ in atTop, z ∈ valid P K := by
  unfold StrictTail at hs
  filter_upwards [hs,eventually_ge_atTop (0:ℝ)] with z he hz
  exact (valid_iff hp hk hz).mpr fun c hc hb => (he c hc hb).le

end Patterns.Weighted.Recovery
