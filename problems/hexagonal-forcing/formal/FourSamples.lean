import FirstThree
import SameMass

/-! Counterexamples to two possible rules for reconstructing a complete
distribution, among genuine minima with forcing number six. -/
namespace Hex.Honey.Grow
open Finset

theorem no_short_reconstruction :
    ∃ A B, Optimal A 6 ∧ Optimal B 6 ∧ ¬ Congruent A B ∧
      frequency A 6=220 ∧ frequency A 7=1136 ∧ frequency A 8=2692 ∧
      (∀ j < 9, frequency A j=frequency B j) ∧
      frequency A 9=3672 ∧ frequency B 9=3736 ∧
      (maxima A).card=12512 ∧ (maxima B).card=13440 := by
  have a := sixRow10_checked
  have b := sixRow37_checked
  have f : frequency sixRow10.toFinset 9=3672 := a.bins 9
  have g : frequency sixRow37.toFinset 9=3736 := b.bins 9
  refine ⟨_,_,sixRow10_best,sixRow37_best,?_,a.bins 6,a.bins 7,a.bins 8,?_,f,g,a.count,b.count⟩
  · intro h
    have := h.frequencies 9
    omega
  intro j l
  rcases (show j < 6 ∨ j=6 ∨ j=7 ∨ j=8 by omega) with h|h|h|h
  · have u : ∀ A, Optimal A 6 → frequency A j=0 := by
      intro A v
      by_contra w
      have := forcing_le_bin (Nat.pos_of_ne_zero w)
      have := v.2.2.1
      omega
    exact (u _ sixRow10_best).trans (u _ sixRow37_best).symm
  all_goals rw [a.bins,b.bins,h]; rfl

theorem mass_and_first_fail :
    ∃ A B, Optimal A 6 ∧ Optimal B 6 ∧ ¬ Congruent A B ∧
      (maxima A).card=2560 ∧ (maxima B).card=2560 ∧
      frequency A 6=480 ∧ frequency B 6=480 ∧ frequency A 7=1152 ∧ frequency B 7=1120 := by
  have a := sixRow68_checked
  have b := sixRow99_checked
  have f : frequency sixRow68.toFinset 7=1152 := a.bins 7
  have g : frequency sixRow99.toFinset 7=1120 := b.bins 7
  refine ⟨_,_,sixRow68_best,sixRow99_best,?_,a.count,b.count,a.bins 6,b.bins 6,f,g⟩
  intro h
  have := h.frequencies 7
  omega

end Hex.Honey.Grow
