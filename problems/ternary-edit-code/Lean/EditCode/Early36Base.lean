import EditCode.SplitThirteenShards
import EditCode.Section15.LiftedBounds

namespace EditCode.SplitSections

abbrev CheckedTwelveShards := ∀ q ∈ shapes, shard q.1 q.2.1 q.2.2 12 = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem swapHead : ∀ w : Word, firstSymbol (PackedSections.Fourteen.swapWord w) =
  PackedSections.Fourteen.swapDigit (firstSymbol w) := by decide +kernel

theorem leading_count_swap (xs : List Word) (i : Digit) :
    symbolCount (xs.map PackedSections.Fourteen.swapWord) firstSymbol i =
      symbolCount xs firstSymbol (PackedSections.Fourteen.swapDigit i) := by
  have eq : ∀ a b : Digit, (PackedSections.Fourteen.swapDigit a == b) =
    (a == PackedSections.Fourteen.swapDigit b) := by decide
  simp [symbolCount,symbolSection,List.filter_map,Function.comp_def,swapHead,eq]

private theorem zeroThirteen_impossible (verified : CheckedTwelveShards) {c : List Word}
    (hc : ValidCode c) (h0 : symbolCount c firstSymbol 0 = 13)
    (h1 : 12 ≤ symbolCount c firstSymbol 1) (h2 : 11 ≤ symbolCount c firstSymbol 2) : False := by
  let a := (PackedSections.slice c (some 0)).length
  let b := (PackedSections.slice c (some 1)).length
  let d := (PackedSections.slice c (some 2)).length
  have sum := (PackedSections.subCounts c).1.trans h0
  change a+b+d=13 at sum
  have bounded (i : Digit) := PackedSections.subcount_le_six Five.Kernel.length_le_eleven_of_seven hc
    (by omega : 12 ≤ symbolCount c firstSymbol 0) i
  have A : a < 7 := Nat.lt_succ_of_le (bounded 0)
  have B : b < 7 := Nat.lt_succ_of_le (bounded 1)
  have D : d ≤ 6 := bounded 2
  have member : (a,b,d) ∈ shapes := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr A,List.mem_filterMap.mpr ⟨b,List.mem_range.mpr B,?_⟩⟩
    simp [show a+b ≤ 13 by omega,show 13-(a+b)=d by omega,D]
  have yes := plan_complete_in PackedAdj.adj PackedAdj.Native.sound hc (fun w _ => BitSearch.in_whole w)
    (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl d) h1 h2
  have no := verified _ member
  simp [shard,yes] at no

/-- A word set of size at least 37 has quotas 13,12,11 after permuting the
    labels: all three leading-symbol classes are at most 13, and their sum is
    at least 37. The remaining 21 shard values can be reserved for exactly 36. -/
theorem upper36_of_twelve_shards (no14 : FixedSection.Section15.Native.ExcludesOn36 14)
    (verified : CheckedTwelveShards) (c : List Word) (hc : ValidCode c) : c.length ≤ 36 := by
  apply Nat.le_of_not_gt
  intro large
  have bound {ys : List Word} (hy : ValidCode ys) (len : 36 ≤ ys.length) (i : Digit) :
      symbolCount ys firstSymbol i ≤ 13 := by
    have := lift_section_cap firstSymbol (size := 36) (k := 14) (by decide)
      (FixedSection.Section15.Native.cap14_of_exclusion no14) hy len i
    omega
  have some13 : ∃ i, symbolCount c firstSymbol i = 13 := by
    apply Classical.byContradiction
    intro no
    have t0 : symbolCount c firstSymbol 0 ≠ 13 := fun eq => no ⟨0,eq⟩
    have t1 : symbolCount c firstSymbol 1 ≠ 13 := fun eq => no ⟨1,eq⟩
    have t2 : symbolCount c firstSymbol 2 ≠ 13 := fun eq => no ⟨2,eq⟩
    have := bound hc (by omega) 0
    have := bound hc (by omega) 1
    have := bound hc (by omega) 2
    have := symbolCount_sum c firstSymbol
    omega
  obtain ⟨i,hi⟩ := some13
  obtain ⟨ys,hy,len,count⟩ := ProfileCensus.realize_section_zero c hc i
  have h0 := count.trans hi
  have b1 := bound hy (by omega) 1
  have b2 := bound hy (by omega) 2
  have total := symbolCount_sum ys firstSymbol
  by_cases enough : 12 ≤ symbolCount ys firstSymbol 1
  · exact zeroThirteen_impossible verified hy h0 enough (by omega)
  · apply zeroThirteen_impossible verified (PackedSections.Fourteen.swap_valid hy)
    · rw [leading_count_swap]; exact h0
    · rw [leading_count_swap]
      change 12 ≤ symbolCount ys firstSymbol 2
      omega
    · rw [leading_count_swap]
      change 11 ≤ symbolCount ys firstSymbol 1
      omega

end EditCode.SplitSections
