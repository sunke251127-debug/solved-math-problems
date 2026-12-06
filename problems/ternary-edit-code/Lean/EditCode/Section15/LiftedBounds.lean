import EditCode.SectionCap
import EditCode.Section15.Global42

namespace EditCode.FixedSection.Section15.Native

def ExcludesOn36 (n : Nat) : Prop := ∀ {xs : List Word}, ValidCode xs → xs.length = 36 →
  ∀ i : Digit, symbolCount xs firstSymbol i ≠ n

theorem cap14_of_exclusion (no14 : ExcludesOn36 14) (c : List Word)
    (hc : ValidCode c) (hn : c.length = 36) (i : Digit) :
    symbolCount c firstSymbol i < 14 := by
  have neq := no14 hc hn i
  apply Nat.lt_of_not_ge
  intro h
  have size := anySection_upper hc i (show 15 ≤ symbolCount c firstSymbol i by omega)
  omega

theorem globalUpper39_of_exclusion (no14 : ExcludesOn36 14) (c : List Word)
    (hc : ValidCode c) : c.length ≤ 39 :=
  global_bound_of_section_cap firstSymbol (size := 36) (k := 14) (by decide)
    (cap14_of_exclusion no14) c hc

theorem globalUpper36_of_exclusions (no14 : ExcludesOn36 14) (no13 : ExcludesOn36 13)
    (c : List Word) (hc : ValidCode c) : c.length ≤ 36 := by
  apply global_bound_of_section_cap firstSymbol (size := 36) (k := 13) (by decide) _ c hc
  intro xs hv hn i
  have cap := cap14_of_exclusion no14 xs hv hn i
  have neq := no13 hv hn i
  omega

end EditCode.FixedSection.Section15.Native
