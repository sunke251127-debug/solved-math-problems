import Patterns.ScoreThreeSigns
import Patterns.ScoreThreeRoot
import Patterns.ScoreTwoStrict

/-!
# Classification at the first three scores

The two cutoff choices share the same three columns. For every
eligible finite observation the set of failing activities is an
open ray, preceded by a unique equality. All other supported
observations through score three are strict at every activity.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Joint

def Eligible (P K : ℕ) (c : Center) : Prop :=
  (K = 2 ∨ K = 3) ∧ ∃ d u, Placed d P c u ∧ d.allowed c.n

def Threshold (P K : ℕ) (c : Center) (t : ℝ) : Prop :=
  0 < t ∧ ∀ z : ℝ, 0 ≤ z →
    (contact P K c z ↔ z = t) ∧ (fails P K c z ↔ t < z)

variable {P K : ℕ} {c : Center} {z y t : ℝ}

theorem eligible_iff :
    Eligible P K c ↔ (K = 2 ∨ K = 3) ∧ c.k = 3 ∧ c.p = P ∧
      ((P = 1 ∧ c.base = false ∧ c.start = false ∧ 10 ≤ c.n ∧ c.n ≤ 12) ∨
       (P = 1 ∧ c.base = true ∧ c.start = true ∧ 8 ≤ c.n) ∨
       (P = 2 ∧ c.base = true ∧ c.start = true ∧ 18 ≤ c.n)) := by
  constructor
  · rintro ⟨hk,d,u,hd,hl⟩
    refine ⟨hk,hd.score,hd.actual.trans hd.cutoff.symm,?_⟩
    cases d with
    | asc => exact Or.inl ⟨hd.cutoff,hd.base,hd.start,hl⟩
    | desc => exact Or.inr (Or.inl ⟨hd.cutoff,hd.base,hd.start,hl⟩)
    | longer => exact Or.inr (Or.inr ⟨hd.cutoff,hd.base,hd.start,hl⟩)
  rintro ⟨hk,he,hp,⟨hm,hb,hs,hn,hu⟩|⟨hm,hb,hs,hn⟩|⟨hm,hb,hs,hn⟩⟩
  · exact ⟨hk,.asc,c.n-6,⟨hm,hp.trans hm,hb,hs,show c.n = 6+(c.n-6) by omega,he⟩,hn,hu⟩
  · exact ⟨hk,.desc,c.n-7,⟨hm,hp.trans hm,hb,hs,show c.n = 7+(c.n-7) by omega,he⟩,hn⟩
  exact ⟨hk,.longer,c.n-9,⟨hm,hp.trans hm,hb,hs,show c.n = 9+(c.n-9) by omega,he⟩,hn⟩

theorem of_weak (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k ≤ 3) (h : c.gap z ≤ reference P K z) :
    Eligible P K c := by
  have h₃ := le_antisymm he (ScoreTwo.score_ge_three hp hk hz hc hi h)
  obtain ⟨d,u,hd⟩ := placement hp hk hz hc hi h₃ h
  have ht := (forced hp hk hz hc hi h₃ h).2.2.1
  refine ⟨ht,d,u,hd,?_⟩
  rw [hd.length,← d.lead_iff]
  apply d.lead_neg (by positivity : (0:ℝ) ≤ u) hz
  rcases h.eq_or_lt with ha|ha
  · exact ((hd.signs ht hz).1.mp ⟨hc,hi,ha⟩).le
  exact ((hd.signs ht hz).2.mp ⟨hc,hi,ha⟩).le

theorem Eligible.threshold (h : Eligible P K c) : ∃! t, Threshold P K c t := by
  obtain ⟨hk,d,u,hd,hl⟩ := h
  rw [hd.length,← d.lead_iff] at hl
  obtain ⟨t,⟨ht,he⟩,huniq⟩ := d.root (by positivity : (0:ℝ) ≤ u) hl
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := hd.signs hk hz
    rw [ha,hb]
    exact d.sign (by positivity) ht he hz
  rintro r ⟨hr,hg⟩
  exact huniq r ⟨hr,(hd.signs hk hr.le).1.mp ((hg r hr.le).1.mpr rfl)⟩

theorem possible (hp : 1 ≤ P) (hk : 1 ≤ K) (he : c.k ≤ 3) :
    (∃ z : ℝ, 0 ≤ z ∧ fails P K c z) ↔ Eligible P K c := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact of_weak hp hk hz h.1 h.2.1 he h.2.2.le
  intro h
  obtain ⟨t,⟨ht,hg⟩,_⟩ := h.threshold
  exact ⟨t+1,by positivity,(hg _ (by positivity)).2.mpr (lt_add_one t)⟩

theorem possible_contact (hp : 1 ≤ P) (hk : 1 ≤ K) (he : c.k ≤ 3) :
    (∃ z : ℝ, 0 ≤ z ∧ contact P K c z) ↔ Eligible P K c := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact of_weak hp hk hz h.1 h.2.1 he h.2.2.le
  intro h
  obtain ⟨t,⟨ht,hg⟩,_⟩ := h.threshold
  exact ⟨t,ht.le,(hg t ht.le).1.mpr rfl⟩

theorem irreversible (hp : 1 ≤ P) (hk : 1 ≤ K) (he : c.k ≤ 3)
    (hz : 0 ≤ z) (hy : z ≤ y) (hf : fails P K c z) : fails P K c y := by
  obtain ⟨t,⟨_,hg⟩,_⟩ := ((possible hp hk he).mp ⟨z,hz,hf⟩).threshold
  exact (hg y (hz.trans hy)).2.mpr (((hg z hz).2.mp hf).trans_le hy)

theorem after_contact (hp : 1 ≤ P) (hk : 1 ≤ K) (he : c.k ≤ 3)
    (hz : 0 ≤ z) (hy : z < y) (hf : contact P K c z) : fails P K c y := by
  obtain ⟨t,⟨_,hg⟩,_⟩ := ((possible_contact hp hk he).mp ⟨z,hz,hf⟩).threshold
  exact (hg y (hz.trans hy.le)).2.mpr (((hg z hz).1.mp hf).symm.trans_lt hy)

end Patterns.Weighted.ScoreThree
