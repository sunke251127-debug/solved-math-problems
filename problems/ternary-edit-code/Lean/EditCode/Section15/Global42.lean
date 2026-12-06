import EditCode.Section15.ExhaustiveNative

namespace EditCode.FixedSection.Section15.Native

theorem globalUpper42 (c : List Word) (hc : ValidCode c) : c.length ≤ 42 := by
  by_cases small : c.length ≤ 35
  · omega
  · have bound (i : Digit) : symbolCount c firstSymbol i ≤ 14 := by
      apply Nat.le_of_not_gt
      intro h
      exact small (anySection_upper hc i h)
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    have total := symbolCount_sum c firstSymbol
    omega

end EditCode.FixedSection.Section15.Native
