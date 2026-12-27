import Patterns.ChampionBreaks

/-!
# The lower envelope of the surviving lines

Use weak inequalities on both sides of each switch. This keeps
both scores where they tie. An upper cutoff can remove the last
line or the last two lines.
-/

noncomputable section
namespace Patterns.Weighted.Champion

variable {P K J k i : ℕ} {z : ℝ}

def Candidate (P K J k : ℕ) : Prop :=
  if P=5 then 5 ≤ k ∧ k ≤ 7 ∧ k ≤ J else k=K

def Active (P K J : ℕ) (z : ℝ) (k : ℕ) : Prop :=
  if P=5 then
    k=5 ∧ (J<6 ∨ z≤r) ∨
    k=6 ∧ 6≤J ∧ r≤z ∧ (J<7 ∨ z≤s) ∨
    k=7 ∧ 7≤J ∧ s≤z
  else k=K

theorem active_exists (P K J : ℕ) (z : ℝ) : ∃ k, Active P K J z k := by
  by_cases h : P=5
  · simp only [Active,if_pos h]
    by_cases h₁ : J<6 ∨ z≤r
    · exact ⟨5,.inl ⟨rfl,h₁⟩⟩
    push Not at h₁
    by_cases h₂ : J<7 ∨ z≤s
    · exact ⟨6,.inr (.inl ⟨rfl,h₁.1,h₁.2.le,h₂⟩)⟩
    push Not at h₂
    exact ⟨7,.inr (.inr ⟨rfl,h₂.1,h₂.2.le⟩)⟩
  exact ⟨K,by rw [Active,if_neg h]⟩

theorem Active.candidate (h : Active P K J z k) (hJ : 5 ≤ J) : Candidate P K J k := by
  unfold Active at h
  unfold Candidate
  split_ifs at h ⊢
  · rcases h with ⟨rfl,_⟩|⟨rfl,hl,_⟩|⟨rfl,hl,_⟩ <;> omega
  exact h

theorem Active.le (h : Active P K J z k) (hi : Candidate P K J i) :
    row P k z ≤ row P i z := by
  by_cases hP : P=5
  · subst P
    rw [Active,if_pos rfl] at h
    rw [Candidate,if_pos rfl] at hi
    rcases h with ⟨rfl,h⟩|⟨rfl,_,hl,hr⟩|⟨rfl,_,h⟩
    · rcases (by omega : i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl
      · exact le_rfl
      · exact five_six.mpr (h.resolve_left (by omega))
      have he := h.resolve_left (by omega)
      exact (five_six.mpr he).trans (six_seven.mpr (he.trans ordered.2.le))
    · rcases (by omega : i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl
      · exact six_five.mpr hl
      · exact le_rfl
      exact six_seven.mpr (hr.resolve_left (by omega))
    rcases (by omega : i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl
    · exact (seven_six.mpr h).trans (six_five.mpr (ordered.2.le.trans h))
    · exact seven_six.mpr h
    exact le_rfl
  rw [Active,if_neg hP] at h
  rw [Candidate,if_neg hP] at hi
  rw [h,hi]

theorem active_of_le (h : Candidate P K J k)
    (hl : ∀ i, Candidate P K J i → row P k z ≤ row P i z) : Active P K J z k := by
  by_cases hP : P=5
  · subst P
    rw [Candidate,if_pos rfl] at h
    have hu (i : ℕ) (hi : 5 ≤ i ∧ i ≤ 7 ∧ i ≤ J) : row 5 k z ≤ row 5 i z :=
      hl i (by rwa [Candidate,if_pos rfl])
    rw [Active,if_pos rfl]
    rcases (by omega : k=5 ∨ k=6 ∨ k=7) with rfl|rfl|rfl
    · refine .inl ⟨rfl,?_⟩
      exact or_iff_not_imp_left.mpr fun he => five_six.mp (hu 6 (by omega))
    · refine .inr (.inl ⟨rfl,h.2.2,six_five.mp (hu 5 (by omega)),?_⟩)
      exact or_iff_not_imp_left.mpr fun he => six_seven.mp (hu 7 (by omega))
    exact .inr (.inr ⟨rfl,h.2.2,seven_six.mp (hu 6 (by omega))⟩)
  rw [Active,if_neg hP]
  rwa [Candidate,if_neg hP] at h

end Patterns.Weighted.Champion
