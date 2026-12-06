import EditCode.ProfileCounts
import EditCode.Orbit
import EditCode.MatrixSearch
import EditCode.FiveBridge

namespace EditCode.ProfileCensus

def NoHighSections : Prop := ∀ k, 13 ≤ k → k ≤ 15 →
  ¬ ∃ xs : List Word, ValidCode xs ∧ xs.length = 36 ∧ symbolCount xs firstSymbol 0 = k

def CheckedProfiles : Prop := ∀ k, 4 ≤ k → k ≤ 6 → ∀ q ∈ fixedProfiles k,
  MatrixSearch.profileTest q.matrix = false

theorem upper_of_checked_profiles
    (firstCap : ∀ xs : List Word, ValidCode xs → xs.length = 36 → ∀ i, symbolCount xs firstSymbol i ≤ 12)
    (cellCap : ∀ xs : List Word, ValidCode xs → ∀ i j, endMatrix xs i j ≤ 7)
    (empty : ∀ k, 4 ≤ k → k ≤ 7 → ∀ q ∈ fixedProfiles k,
      ¬ ∃ xs : List Word, ValidCode xs ∧ xs.length = 36 ∧ cornersOf (endMatrix xs) = q) :
    ∀ xs : List Word, ValidCode xs → xs.length ≤ 35 :=
  upper_of_representatives firstCap cellCap
    (fun k lo hi q h => empty k lo hi q (fixed_of_mem lo hi h))

/-- Excluding the three exceptional sizes for the single symbol zero suffices. -/
theorem firstCap_of_exceptional
    (five : ∀ {c : List Five.Vertex}, c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      c.length ≤ 15)
    (noHigh : NoHighSections)
    (xs : List Word) (hv : ValidCode xs) (hn : xs.length = 36) (i : Digit) :
    symbolCount xs firstSymbol i ≤ 12 := by
  have bound := five (rowProjection_valid hv i)
  simp only [rowProjection, List.length_map] at bound
  change symbolCount xs firstSymbol i ≤ 15 at bound
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨ys,hy,hl,he⟩ := realize_section_zero xs hv i
  exact noHigh _ (by omega) bound ⟨ys,hy,hl.trans hn,he⟩

private theorem peak_of_fixed {k : Nat} {q : Corners} (h : q ∈ fixedProfiles k) :
    matrixPeak q.matrix = k := by
  simp only [fixedProfiles, fixedBlock, block, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨a,_,b,_,⟨_,hf⟩,_⟩ := h
  have t := of_decide_eq_true hf
  exact t.2.2.2.2.2

/-- The only remaining computations are the three oversized zero sections and
    the 80 matrix representatives with peaks four, five and six. -/
theorem upper_from_three_sections_and_eighty_profiles
    (five : ∀ {c : List Five.Vertex}, c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      c.length ≤ 15)
    (six : ∀ {xs : List Word}, ValidCode xs → Balanced (endMatrix xs) →
      ∀ i j : Digit, endMatrix xs i j ≤ 6)
    (noHigh : NoHighSections) (checked : CheckedProfiles) :
    ∀ xs : List Word, ValidCode xs → xs.length ≤ 35 := by
  have firstCap := firstCap_of_exceptional five noHigh
  apply upper_of_checked_profiles firstCap endMatrix_le_seven
  intro k lo _ q hq
  rintro ⟨xs,hv,hn,he⟩
  have hm := balanced_ends hn (firstCap xs hv hn) (last_cap_from_first firstCap xs hv hn)
  have eq : endMatrix xs = q.matrix := he ▸ (recover_matrix hm).symm
  have top := peak_of_fixed hq
  rw [← eq] at top
  have h6 (i j : Digit) := six hv hm i j
  have cap : matrixPeak (endMatrix xs) ≤ 6 := by
    simp only [matrixPeak, max3, Nat.max_le]
    exact ⟨⟨h6 0 0,h6 0 1,h6 0 2⟩,⟨h6 1 0,h6 1 1,h6 1 2⟩,h6 2 0,h6 2 1,h6 2 2⟩
  exact MatrixSearch.excludes (checked k lo (by omega) q hq) hv eq

end EditCode.ProfileCensus
