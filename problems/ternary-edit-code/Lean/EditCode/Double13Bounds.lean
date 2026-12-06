import EditCode.Mixed36
import EditCode.Remaining
import EditCode.PrefixFourteenNative

namespace EditCode.Double13

abbrev ImpossibleRows (k0 k1 k2 : Nat) := ∀ {c : List Word}, ValidCode c →
  symbolCount c firstSymbol 0 = k0 → symbolCount c firstSymbol 1 = k1 →
  k2 ≤ symbolCount c firstSymbol 2 → False

/-- On 36 words, a section with 13 words leaves one of two ordered profiles. -/
theorem no_thirteen (double : ImpossibleRows 13 13 10) (mixed : ImpossibleRows 13 12 11) :
    Remaining.NoZeroSection 13 := by
  intro xs hx hlen hrow
  have cap (i : Digit) : symbolCount xs firstSymbol i ≤ 13 := by
    have bound := FixedSection.Section15.Native.cap14_of_exclusion
      PackedSections.Native.no_fourteen_any xs hx hlen i
    omega
  obtain ⟨c,hc,hn,row,lim,order⟩ := SplitSections.orient xs hx hlen hrow cap
  have total := symbolCount_sum c firstSymbol
  have h1 := lim 1
  by_cases h : symbolCount c firstSymbol 1 = 13
  · exact double hc row h (by omega)
  · exact mixed hc row (by omega) (by omega)

theorem upper37_of_double (double : ImpossibleRows 13 13 10)
    (c : List Word) (hc : ValidCode c) : c.length ≤ 37 := by
  apply Nat.le_of_not_gt
  intro large
  let xs := c.take 38
  have hv := hc.take 38
  have hx : xs.length = 38 := by simp [xs,List.length_take,Nat.min_eq_left (by omega : 38 ≤ c.length)]
  have cap {ys : List Word} (hy : ValidCode ys) (hl : ys.length = 38) (i : Digit) :
      symbolCount ys firstSymbol i ≤ 13 := by
    have h := lift_section_cap firstSymbol (size := 36) (k := 14) (by decide)
      (FixedSection.Section15.Native.cap14_of_exclusion PackedSections.Native.no_fourteen_any)
      hy (by omega) i
    omega
  have total := symbolCount_sum xs firstSymbol
  have a : symbolCount xs firstSymbol 0 ≤ 13 := cap hv hx 0
  have b : symbolCount xs firstSymbol 1 ≤ 13 := cap hv hx 1
  have d : symbolCount xs firstSymbol 2 ≤ 13 := cap hv hx 2
  have ex : ∃ i, symbolCount xs firstSymbol i = 13 := by
    by_cases h : symbolCount xs firstSymbol 0 = 13
    · exact ⟨0,h⟩
    by_cases g : symbolCount xs firstSymbol 1 = 13
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨ys,hy,hl,h0⟩ := ProfileCensus.realize_section_zero xs hv i
  have length := hl.trans hx
  have zero := h0.trans hi
  have count := symbolCount_sum ys firstSymbol
  have one := cap hy length 1
  have two := cap hy length 2
  by_cases h : symbolCount ys firstSymbol 1 = 13
  · exact double hy zero h (by omega)
  · apply double (PackedSections.Fourteen.swap_valid hy)
    · rw [SplitSections.leading_count_swap]
      exact zero
    · rw [SplitSections.leading_count_swap]
      change symbolCount ys firstSymbol 2 = 13
      omega
    · rw [SplitSections.leading_count_swap]
      change 10 ≤ symbolCount ys firstSymbol 1
      omega

theorem exact_of_profiles (double : ImpossibleRows 13 13 10) (mixed : ImpossibleRows 13 12 11)
    (matrices : ∀ k, 4 ≤ k → k ≤ 6 → ∀ q ∈ ProfileCensus.fixedProfiles k, ¬Remaining.sixSix q →
      ∀ xs : List Word, ValidCode xs → endMatrix xs ≠ q.matrix) :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) :=
  Remaining.exact_of_remaining (no_thirteen double mixed)
    (fun _ hc hn => PackedSections.Native.no_fourteen hc hn) matrices

end EditCode.Double13
