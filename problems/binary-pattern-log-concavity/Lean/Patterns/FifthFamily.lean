import Patterns.FifthComparison

/-!
# Reduction of the cross-pattern result through activity 35

For all admissible centers except one score with three splits,
assume strict comparison with their own column limits. This is
the separate estimate in 01-zeta2.md. The remaining comparisons,
attainment and identification of the minimizers use actual words.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Axis Low Family

def selected (c : Center) : Prop :=
  c.base = true ∧ c.start = true ∧ c.p = 2 ∧ c.k = 5

/-- This hypothesis leaves out exactly score five of the three
four-letter descending extras paired with 10. -/
def OtherColumns (P K : ℕ) (z : ℝ) (hz : 0 ≤ z) : Prop :=
  ∀ c : Center, c.fits P K → 0 < c.row z c.k → ¬selected c →
    let w := c.atWeight z hz
    column w.model (w.correction false) c.k < c.gap z

def exception (P K : ℕ) (t z : ℝ) : Prop :=
  P = 2 ∧ (K = 4 ∨ K = 5) ∧ t < z

variable {P K : ℕ} {z t : ℝ} {c : Center} {i : ℕ}

theorem OtherColumns.strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (h : OtherColumns P K z hz) (hc : c.fits P K) (hi : 0 < c.row z c.k)
    (ho : ¬selected c) : reference P K z < c.gap z := by
  rw [reference_eq hp hk hz]
  exact ((c.atWeight z hz).envelope_le_column P hp z hz hc.1 le_rfl K c.k hk hc.2).trans_lt
    (h c hc hi ho)

theorem selected_strict (hp : 2 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hle : z ≤ 35)
    (ht : 0 < t) (he : septic t = 0) (hn : ¬exception P K t z)
    (hc : c.fits P K) (hi : 0 < c.row z c.k) (hs : selected c) :
    reference P K z < c.gap z := by
  obtain ⟨hb,h₁,h₂,h₅⟩ := hs
  have hp' := hc.1.trans_eq h₂
  have hk' := hc.2.trans_eq h₅
  have hp2 := le_antisymm hp' hp
  subst P
  let w := c.atWeight z hz
  change 0 < w.words c.n c.k at hi
  change _ < w.gap false c.n c.k
  rw [h₅] at hi ⊢
  rcases le_or_gt z t with h|h
  · exact (reference_le hk hz (by decide) hk').trans_lt
      (Fifth.strict w hb h₁ h₂ ((range_iff ht he hz).mpr h) c.n hi)
  have hl : K ≤ 3 := by
    by_contra! hK
    exact hn ⟨rfl,by omega,h⟩
  have h₃ := low_cutoff hk hl (show 34 < z by linarith only [(enclosure ht he).1,h])
  have hv := uniform_lower hz hle
  rw [all_lengths w hb h₁ h₂ c.n hi]
  exact (show reference 2 K z < value z by linarith).trans_le (value_le hz _)

theorem ordinary (hp : 2 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hle : z ≤ 35)
    (ht : 0 < t) (he : septic t = 0) (hn : ¬exception P K t z)
    (h : OtherColumns P K z hz) :
    z ∈ valid P K ∧ reference P K z ∉ values P K z := by
  have hp' : 1 ≤ P := by omega
  have hall (c : Center) (hc : c.fits P K) (hi : 0 < c.row z c.k) :
      reference P K z < c.gap z := by
    by_cases hs : selected c
    · exact selected_strict hp hk hz hle ht he hn hc hi hs
    exact h.strict hp' hk hz hc hi hs
  refine ⟨(valid_iff hp' hk hz).mpr (fun c hc hi => (hall c hc hi).le),?_⟩
  rintro ⟨c,hc,hi,heq⟩
  exact (hall c hc hi).ne heq

theorem selected_minimum (hz : z ∈ band i) (hi : 0 < c.row z c.k) (hs : selected c) :
    value z ≤ c.gap z ∧ (value z = c.gap z ↔
      c.n = i+24 ∨ c.n = i+25 ∧ z = switch i) := by
  obtain ⟨hb,h₁,h₂,h₅⟩ := hs
  let w := c.atWeight z (band_pos hz).le
  change 0 < w.words c.n c.k at hi
  change value z ≤ w.gap false c.n c.k ∧ (value z = w.gap false c.n c.k ↔ _)
  rw [h₅] at hi ⊢
  obtain ⟨_,hm⟩ := words_minimum w hb h₁ h₂ hz
  have e : value z = w.gap false (i+24) 5 :=
    (value_band hz).trans (literal w hb h₁ h₂ (i+12)).2.symm
  rw [e]
  exact hm c.n hi

theorem value_mem (hk : K ≤ 5) (hz : z ∈ band i) : value z ∈ values 2 K z := by
  let w := shortest 2 (by decide) z (band_pos hz).le
  let c := Center.ofFamily w (i+24) 5 (by omega) (by decide)
  obtain ⟨hi,hg⟩ := literal w rfl rfl rfl (i+12)
  exact ⟨c,⟨le_rfl,hk⟩,hi,(value_band hz).trans hg.symm⟩

theorem exceptional (hk : K = 4 ∨ K = 5) (hz : 0 ≤ z)
    (ht : 0 < t) (he : septic t = 0) (hi : z ∈ band i) (h : OtherColumns 2 K z hz) :
    IsLeast (values 2 K z) (value z) ∧ value z < reference 2 K z ∧
    ∀ c : Center, c.fits 2 K → 0 < c.row z c.k →
      (value z = c.gap z ↔ selected c ∧
        (c.n = i+24 ∨ c.n = i+25 ∧ z = switch i)) := by
  have htz := (switch_gt ht he i).trans_le hi.1
  have hlt : value z < reference 2 K z := by
    rw [active ht he htz hk]
    exact below_limit ht he htz
  have ho (c : Center) (hc : c.fits 2 K) (hw : 0 < c.row z c.k) (hn : ¬selected c) :=
    hlt.trans (h.strict (by decide) (by omega) hz hc hw hn)
  refine ⟨⟨value_mem (by omega) hi,?_⟩,hlt,?_⟩
  · rintro _ ⟨c,hc,hw,rfl⟩
    by_cases hs : selected c
    · exact (selected_minimum hi hw hs).1
    exact (ho c hc hw hs).le
  intro c hc hw
  by_cases hs : selected c
  · rw [and_iff_right hs]
    exact (selected_minimum hi hw hs).2
  exact iff_of_false (ho c hc hw hs).ne fun a => hs a.1

theorem classification_35 (hp : 2 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hle : z ≤ 35)
    (ht : 0 < t) (he : septic t = 0) (h : OtherColumns P K z hz) :
    z ∈ valid P K ↔ ¬exception P K t z := by
  constructor
  · rintro hv ⟨rfl,hK,htz⟩
    have hs : 0 < septic z := lt_of_not_ge fun hs => htz.not_ge ((range_iff ht he hz).mp hs)
    exact failure hz hK hs hv
  exact fun hn => (ordinary hp hk hz hle ht he hn h).1

end Patterns.Weighted.Fifth.Steps
