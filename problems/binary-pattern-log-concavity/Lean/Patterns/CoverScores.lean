import Patterns.CriticalOrderBand

/-!
# When does a score bound preserve both the infimum and every tie?

Passing to a subset can leave the infimum unchanged and lose
some minimizing centers. Strict improvement at every omitted
score is equivalent to preserving both the lower bounds and
all the minimizing centers.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint CriticalOrder LongPattern Set

variable {P K J M : ℕ} {z y : ℝ}

def Reduces (P K J : ℕ) (z : ℝ) : Prop :=
  ∀ c : Center, c.fits P K → 0 < c.row z c.k → J < c.k →
    ∃ y ∈ scores P K J z, y < c.gap z

def Global (P K J : ℕ) : Prop :=
  firstOddAtLeast K ≤ J ∧ ∀ z : ℝ, 0 ≤ z → Reduces P K J z

theorem subset (P K J : ℕ) (z : ℝ) : scores P K J z ⊆ values P K z := by
  rintro _ ⟨c,hc,_,hb,rfl⟩
  exact ⟨c,hc,hb,rfl⟩

theorem Reduces.mono (h : Reduces P K J z) (hi : J ≤ M) : Reduces P K M z := by
  intro c hc hb hk
  obtain ⟨y,⟨d,hd,hl,hs,rfl⟩,he⟩ := h c hc hb (hi.trans_lt hk)
  exact ⟨_,⟨d,hd,hl.trans hi,hs,rfl⟩,he⟩

theorem Reduces.lower (h : Reduces P K J z) :
    lowerBounds (scores P K J z) = lowerBounds (values P K z) := by
  apply Set.Subset.antisymm
  · intro a ha
    rintro _ ⟨c,hc,hb,rfl⟩
    rcases le_or_gt c.k J with hi|hi
    · exact ha ⟨c,hc,hi,hb,rfl⟩
    obtain ⟨_,hd,he⟩ := h c hc hb hi
    exact (ha hd).trans he.le
  exact fun _ ha _ he => ha (subset P K J z he)

theorem Reduces.glb (h : Reduces P K J z) :
    IsGLB (scores P K J z) y ↔ IsGLB (values P K z) y := by
  unfold IsGLB
  rw [h.lower]

theorem Reduces.best (h : Reduces P K J z) (c : Center) :
    optimizer P K c z ↔ bandBest P K J c z := by
  constructor
  · rintro ⟨hc,hb,hl⟩
    have hi : c.k ≤ J := by
      by_contra! he
      obtain ⟨_,hd,ht⟩ := h c hc hb he
      exact ht.not_ge (hl.2 (subset _ _ _ _ hd))
    exact ⟨hi,hc,hb,⟨c,hc,hi,hb,rfl⟩,by rw [h.lower]; exact hl.2⟩
  rintro ⟨_,hc,hb,hl⟩
  exact ⟨hc,hb,⟨c,hc,hb,rfl⟩,by rw [← h.lower]; exact hl.2⟩

theorem reduces_iff :
    Reduces P K J z ↔ lowerBounds (scores P K J z) = lowerBounds (values P K z) ∧
      ∀ c : Center, optimizer P K c z → c.k ≤ J := by
  refine ⟨fun h => ⟨h.lower,fun c hc => ((h.best c).mp hc).1⟩,?_⟩
  rintro ⟨he,hh⟩ c hc hb hi
  by_contra hn
  have hl : c.gap z ∈ lowerBounds (scores P K J z) :=
    fun y hy => le_of_not_gt fun hu => hn ⟨y,hy,hu⟩
  rw [he] at hl
  exact hi.not_ge (hh c ⟨hc,hb,⟨c,hc,hb,rfl⟩,hl⟩)

theorem Reduces.valid_iff (h : Reduces P K J z) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K J :=
  and_congr_right fun _ => h.glb.symm

end Patterns.Weighted.Cover
