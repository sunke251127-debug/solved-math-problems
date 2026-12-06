import EditCode.Branches
import EditCode.FiveSevenBridge
import EditCode.MatrixNative
import EditCode.Section15.Global42
import EditCode.Lower

namespace EditCode.Remaining

open ProfileCensus

abbrev NoZeroSection (k : Nat) := ∀ (xs : List Word), ValidCode xs → xs.length = 36 →
  symbolCount xs firstSymbol 0 ≠ k

def sixSix (q : Corners) : Prop := ∃ d < 7, q = ⟨0,6,6,d⟩

/-- Combines independent refutations; the outstanding matrices may use any
    sound checker. No Boolean equivalence between search algorithms is required. -/
theorem exact_of_remaining (n13 : NoZeroSection 13) (n14 : NoZeroSection 14)
    (others : ∀ k, 4 ≤ k → k ≤ 6 → ∀ q ∈ fixedProfiles k, ¬sixSix q →
      ∀ xs : List Word, ValidCode xs → endMatrix xs ≠ q.matrix) :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) := by
  refine ⟨lowerBound,?_⟩
  have firstCap (xs : List Word) (hc : ValidCode xs) (hn : xs.length = 36) (i : Digit) :
      symbolCount xs firstSymbol i ≤ 12 := by
    obtain ⟨ys,hy,hlen,he⟩ := realize_section_zero xs hc i
    have hsize := hlen.trans hn
    have a := n13 ys hy hsize
    have b := n14 ys hy hsize
    have c : symbolCount ys firstSymbol 0 < 15 := by
      apply Nat.lt_of_not_ge
      intro h
      have hh := FixedSection.Section15.Native.anySection_upper hy 0 h
      omega
    omega
  apply upper_of_checked_profiles firstCap endMatrix_le_seven
  intro k lo _ q hq
  rintro ⟨xs,hv,hn,eq⟩
  have hm := balanced_ends hn (firstCap xs hv hn) (last_cap_from_first firstCap xs hv hn)
  have he : endMatrix xs = q.matrix := eq ▸ (recover_matrix hm).symm
  by_cases known : sixSix q
  · obtain ⟨d,hd,rfl⟩ := known
    exact MatrixSearch.Native.no_six_six hd hv he
  · have peak : matrixPeak q.matrix = k := by
      simp only [fixedProfiles, fixedBlock, block, List.mem_flatMap, List.mem_filter] at hq
      obtain ⟨_,_,_,_,⟨_,h⟩,_⟩ := hq
      exact (of_decide_eq_true h).2.2.2.2.2
    have small (i j : Digit) := Five.Kernel.balanced_cell_le_six hv hm i j
    have cap : matrixPeak (endMatrix xs) ≤ 6 := by
      simp only [matrixPeak,max3,Nat.max_le]
      exact ⟨⟨small 0 0,small 0 1,small 0 2⟩,⟨small 1 0,small 1 1,small 1 2⟩,
        small 2 0,small 2 1,small 2 2⟩
    rw [he,peak] at cap
    exact others k lo cap q hq known xs hv he

end EditCode.Remaining
