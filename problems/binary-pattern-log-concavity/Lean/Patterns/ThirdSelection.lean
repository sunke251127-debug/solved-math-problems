import Patterns.ThirdCross

/-!
# The infimum in the band reduces to one sequence

The reference is beaten outside the cap. Every other candidate is
then either an entry of IV up to its split or strictly dominated.
Thus minimizing the one sequence retains every optimizer.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Joint LongPattern

def Wins (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  c.fits P K ∧ c.k ≤ 3 ∧ 0 < c.row z c.k ∧ c.gap z ∈ lowerBounds (scores P K 3 z)

theorem no_winner {P K : ℕ} {z : ℝ} {c : Center} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hu : K ≤ 3) (hz : z ∈ cap P K) : ¬Wins P K c z := by
  rintro ⟨hc,hr,hi,h⟩
  have hv : z ∈ window P K 3 := by rwa [exact_window hp hk hu]
  have hl : IsGLB (scores P K 3 z) (reference P K z) := hv.2
  exact (through_three hp hk hz hc hr hi).not_ge (hl.2 h)

namespace Track

def Outside (d : Track) (z : ℝ) : Prop := 0 ≤ z ∧ firstCoeff d.param 3 z < 0

def Best (d : Track) (z : ℝ) (i : ℕ) : Prop := ∀ j, d.G z i ≤ d.G z j

variable {d : Track} {K i : ℕ} {z : ℝ} {c : Center}

theorem Outside.excluded (hz : d.Outside z) (hk : K = 2 ∨ K = 3) : z ∉ cap d.param K := by
  have hh : firstOddAtLeast K = 3 := by rcases hk with rfl|rfl <;> decide
  intro h
  have he := h.2
  rw [hh] at he
  exact hz.2.not_ge he

theorem Outside.below (hz : d.Outside z) (hd : d.base = true) (hk : K = 2 ∨ K = 3) :
    ∃ i, d.G z i < reference d.param K z := by
  obtain ⟨i,hi⟩ := exists_failure hd hk hz.1 (hz.excluded hk)
  exact ⟨i,((d.word_placed i).gap_eq hz.1).symm.trans_lt hi.2.2⟩

theorem Outside.large (hz : d.Outside z) (hd : d.base = true) : 1 < z := by
  obtain ⟨i,hi⟩ := exists_failure hd (Or.inr rfl) hz.1 (hz.excluded (Or.inr rfl))
  exact (forced d.param_pos (by decide : 1 ≤ 3) hz.1 hi.1 hi.2.1 rfl hi.2.2.le).2.1

theorem Outside.pos (hz : d.Outside z) (hd : d.base = true) : 0 < z :=
  zero_lt_one.trans (hz.large hd)

theorem Outside.mem (hz : d.Outside z) (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i : ℕ) :
    d.G z i ∈ scores d.param K 3 z :=
  ⟨d.word i,(d.word_placed i).fits (by omega),le_rfl,(d.word_placed i).supported (hz.pos hd),
    ((d.word_placed i).gap_eq hz.1).symm⟩

theorem index {e : Track} {u : ℕ} (h : e.allowed (e.origin+u)) :
    ∃ i, u = e.offset+i := by
  apply Nat.exists_eq_add_of_le
  cases e <;> simp only [allowed,origin,offset] at h ⊢ <;> omega

theorem compare_center (hd : d.base = true) (hz : d.Outside z) (hk : K = 2 ∨ K = 3)
    (hc : c.fits d.param K) (he : c.k ≤ 3) (hi : 0 < c.row z c.k) :
    ∃ i, d.G z i ≤ c.gap z ∧ (d.G z i = c.gap z → Placed d d.param c (d.offset+i)) := by
  by_cases hf : c.gap z < reference d.param K z
  · obtain ⟨_,e,u,hm,hu⟩ := of_weak d.param_pos (by omega) hz.1 hc hi he hf.le
    rw [hm.length] at hu
    obtain ⟨i,rfl⟩ := index hu
    by_cases hb : e.base = true
    · obtain rfl := same_column hd hb hm.cutoff
      exact ⟨i,(hm.gap_eq hz.1).ge,fun _ => hm⟩
    have ha : e = asc := by cases e <;> first | rfl | contradiction
    subst e
    have hv : d = desc := by
      have h := hm.cutoff
      cases d <;> first | rfl | contradiction
    subst d
    have hs := (Adjacent.dominates (hz.large hd).le i).trans_eq (hm.gap_eq hz.1).symm
    exact ⟨i+2,hs.le,fun h => (hs.ne h).elim⟩
  obtain ⟨i,h⟩ := hz.below hd hk
  have hv := h.trans_le (not_lt.mp hf)
  exact ⟨i,hv.le,fun e => (hv.ne e).elim⟩

theorem Best.least (h : d.Best z i) (hd : d.base = true) (hz : d.Outside z)
    (hk : K = 2 ∨ K = 3) : IsLeast (scores d.param K 3 z) (d.G z i) := by
  refine ⟨hz.mem hd hk i,?_⟩
  rintro _ ⟨c,hc,he,hi,rfl⟩
  obtain ⟨j,hj,_⟩ := compare_center hd hz hk hc he hi
  exact (h j).trans hj

theorem Best.strict (h : d.Best z i) (hd : d.base = true) (hz : d.Outside z)
    (hk : K = 2 ∨ K = 3) : d.G z i < reference d.param K z := by
  obtain ⟨j,hj⟩ := hz.below hd hk
  exact (h j).trans_lt hj

theorem wins_iff (hd : d.base = true) (hz : d.Outside z) (hk : K = 2 ∨ K = 3) :
    Wins d.param K c z ↔ ∃ i, Placed d d.param c (d.offset+i) ∧ d.Best z i := by
  constructor
  · rintro ⟨hc,he,hi,hm⟩
    obtain ⟨i,hu,hv⟩ := compare_center hd hz hk hc he hi
    exact ⟨i,hv (le_antisymm hu (hm (hz.mem hd hk i))),fun j => hu.trans (hm (hz.mem hd hk j))⟩
  rintro ⟨i,hc,h⟩
  refine ⟨hc.fits (by omega),hc.score.le,hc.supported (hz.pos hd),?_⟩
  rw [hc.gap_eq hz.1]
  exact (h.least hd hz hk).2

end Track
end Patterns.Weighted.ScoreThree
