import Patterns.PermanentTransfer

/-!
# The score and word length bounds are both sharp

The last score in the table also has the greatest word length.
Its permanent failure shows why a bound of thirteen cannot
replace fourteen across all exceptional parameters.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Filter

variable {P K : ℕ} {c : Center}

theorem Listed.short (h : Listed P K c) : c.n ≤ 30 := by
  obtain ⟨_,_,_,hk,_⟩ := bounds h.parameters
  have hs := h.score
  rw [h.length]
  unfold marked at hs
  unfold size
  split_ifs at hs ⊢ <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at hs <;> omega

def longest : Center := ⟨false,false,5,0,30,14,by decide,by decide,by decide⟩

theorem listed_longest : Listed 5 4 longest := by
  exact ⟨Or.inl ⟨rfl,Or.inl rfl⟩,rfl,by decide,rfl,rfl⟩

theorem sharp : ∃ c : Center, c.k=14 ∧ c.n=30 ∧ ∀ᶠ z : ℝ in atTop, fails 5 4 c z :=
  ⟨longest,rfl,rfl,listed_longest.eventually⟩

theorem thirteen : ¬High 5 4 13 := by
  intro h
  unfold High at h
  obtain ⟨c,hk,_,hc⟩ := sharp
  obtain ⟨_,hs,he⟩ := (h.and hc).exists
  exact he.2.2.asymm (hs _ he.1 (by omega) he.2.1)

end Patterns.Weighted.Permanent
