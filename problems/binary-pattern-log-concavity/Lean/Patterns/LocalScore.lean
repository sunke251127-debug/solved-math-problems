import Patterns.LocalMargin

/-!
# Removing high scores without assuming control of every failure

Only the high-score estimate and the pointwise separation are used
to produce a single cutoff. At an invalid weight a high score might
still fail. Some bounded observation then strictly improves it.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

/-- A weak consequence of the uniform score estimate. Only reciprocal
integer losses are needed, and the floor already ranges over p ≥ P. -/
def ScoreTail (P K : ℕ) (U : ℝ) :=
  ∀ m : ℕ, ∃ J : ℕ, ∀ z ∈ Icc 1 U, ∀ c : Center, c.fits P K →
    J < c.k → 0 < c.row z c.k → (1 - room m) * bulk P z ≤ c.gap z

/-- Every high supported score is beaten by a bounded observation.
This conclusion concerns values and does not exclude all high failures. -/
def ScoreCut (P K J : ℕ) (z : ℝ) :=
  ∀ d : Center, d.fits P K → J < d.k → 0 < d.row z d.k →
    ∃ c : Center, c.fits P K ∧ c.p ≤ J ∧ c.k ≤ J ∧ c.n ≤ J ∧
      0 < c.row z c.k ∧ c.gap z < d.gap z

variable {P K N : ℕ} {U t z : ℝ} {c : Center}

theorem sample.below (h : sample P K N z) (hp : 1 ≤ P) (hz : 0 < z) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ N ∧ c.k ≤ N ∧ c.n ≤ N ∧
      0 < c.row z c.k ∧ c.gap z < (1 - room N) * bulk P z := by
  obtain ⟨c,hc,hp',hk,hn,hi,hg⟩ := h
  refine ⟨c,hc,hp',hk,hn,hi,?_⟩
  linarith only [hg,mul_le_of_le_one_right (room_pos N).le (bulk_le_one hp hz)]

theorem ScoreTail.cut (h : ScoreTail P K U) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : ∀ z ∈ Icc 1 U, Separated P K z) : ∃ J, ∀ z ∈ Icc 1 U, ScoreCut P K J z := by
  obtain ⟨n,hn⟩ := uniform_sample hp hk isCompact_Icc
    (fun _ hz => zero_lt_one.trans_le hz.1) hs
  obtain ⟨j,hj⟩ := h n
  refine ⟨max n j,?_⟩
  intro z hz d hd hd' hi
  obtain ⟨c,hc,hp',hk',hn',hi',hg⟩ := (hn z hz).below hp (zero_lt_one.trans_le hz.1)
  have he := hj z hz d hd ((le_max_right n j).trans_lt hd') hi
  exact ⟨c,hc,hp'.trans (le_max_left _ _),hk'.trans (le_max_left _ _),
    hn'.trans (le_max_left _ _),hi',hg.trans_le he⟩

theorem ScoreTail.small (h : ScoreTail P K U) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hu : 16*U ≤ (max 16 ((P:ℝ)+2))^2) : ∃ J, ∀ z ∈ Icc 1 U, ScoreCut P K J z :=
  h.cut hp hk fun _ hz => separated_small hp K (zero_lt_one.trans_le hz.1)
    ((mul_le_mul_of_nonneg_left hz.2 (by norm_num)).trans hu)

theorem ScoreCut.optimizer (h : ScoreCut P K N z) (ho : optimizer P K c z) : c.k ≤ N := by
  by_contra! hl
  obtain ⟨d,hd,_,_,_,hi,hg⟩ := h c ho.1 hl ho.2.1
  exact hg.not_ge (ho.2.2.2 ⟨d,hd,hi,rfl⟩)

end Patterns.Weighted.LocalAxis
