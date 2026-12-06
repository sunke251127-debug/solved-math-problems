import EditCode.Prefix14.Symmetry
import EditCode.PackedAdjNative
import EditCode.FiveKernelSeven
import EditCode.Orbit

namespace EditCode.PackedSections.Fourteen

private theorem shapes : ∀ a b d : Fin 7, a.val + b.val + d.val = 14 → d.val ≤ b.val →
    (a = 2 ∧ b = 6) ∨
    (a = 3 ∧ b = 6) ∨
    (a = 4 ∧ b = 5) ∨
    (a = 4 ∧ b = 6) ∨
    (a = 5 ∧ b = 5) ∨
    (a = 5 ∧ b = 6) ∨
    (a = 6 ∧ b = 4) ∨
    (a = 6 ∧ b = 5) ∨
    (a = 6 ∧ b = 6) := by decide

/-- All nine normalized quota checks exclude an arbitrary leading digit of frequency 14. -/
theorem any_of_nine
    (p266 : Impossible 2 6 6)
    (p365 : Impossible 3 6 5)
    (p455 : Impossible 4 5 5)
    (p464 : Impossible 4 6 4)
    (p554 : Impossible 5 5 4)
    (p563 : Impossible 5 6 3)
    (p644 : Impossible 6 4 4)
    (p653 : Impossible 6 5 3)
    (p662 : Impossible 6 6 2)
    {xs : List Word} (hc : ValidCode xs) (hn : xs.length = 36) (s : Digit) :
    symbolCount xs firstSymbol s ≠ 14 := by
  intro hs
  obtain ⟨ys,hy,hl,he⟩ := ProfileCensus.realize_section_zero xs hc s
  apply Fourteen.no_fourteen_of_cases Five.Kernel.length_le_eleven_of_seven _ hy (hl.trans hn) (he.trans hs)
  intro a b d sum h
  rcases shapes a b d sum h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have last : d.val = 6 := by change 2+6+d.val=14 at sum; omega
    rw [last]
    exact @p266
  · have last : d.val = 5 := by change 3+6+d.val=14 at sum; omega
    rw [last]
    exact @p365
  · have last : d.val = 5 := by change 4+5+d.val=14 at sum; omega
    rw [last]
    exact @p455
  · have last : d.val = 4 := by change 4+6+d.val=14 at sum; omega
    rw [last]
    exact @p464
  · have last : d.val = 4 := by change 5+5+d.val=14 at sum; omega
    rw [last]
    exact @p554
  · have last : d.val = 3 := by change 5+6+d.val=14 at sum; omega
    rw [last]
    exact @p563
  · have last : d.val = 4 := by change 6+4+d.val=14 at sum; omega
    rw [last]
    exact @p644
  · have last : d.val = 3 := by change 6+5+d.val=14 at sum; omega
    rw [last]
    exact @p653
  · have last : d.val = 2 := by change 6+6+d.val=14 at sum; omega
    rw [last]
    exact @p662

end EditCode.PackedSections.Fourteen
