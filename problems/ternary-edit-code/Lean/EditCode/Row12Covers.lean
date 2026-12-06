import EditCode.Row12Ranges
import EditCode.Row12Bridge
import EditCode.Row13ShapeEnvelope
import EditCode.Double13Bounds

namespace EditCode.Row12

abbrev Represented (entries : Array Nat) (xs : List Word) := ∃ i : Fin entries.size,
  ∀ v : Double13.Tail, entries[i.val].testBit v.val = true → Double13.word 0 v ∈ xs

theorem impossible_of_representation {entries : Array Nat} {xs : List Word}
    (hc : ValidCode xs) (rep : Represented entries xs)
    (checked : ∀ i : Fin entries.size, test entries[i.val] = false)
    (two : 12 ≤ symbolCount xs firstSymbol 1) (three : 11 ≤ symbolCount xs firstSymbol 2) : False := by
  obtain ⟨i,source⟩ := rep
  have yes := test_complete hc source two three
  exact Bool.noConfusion ((checked i).symm.trans yes)

theorem impossible_of_envelope {entries : Array Nat} (cover : Double13.Covers 13 entries)
    (checked : ∀ i : Fin entries.size, test entries[i.val] = false) :
    Double13.ImpossibleRows 13 12 11 := by
  intro xs hc zero one two
  obtain ⟨i,hi⟩ := cover _ (rowProjection_valid hc 0)
    (by simpa only [rowProjection,List.length_map,symbolCount] using zero)
  exact impossible_of_representation hc ⟨i,fun v hv => Double13.zero_word_mem ((hi v).mp hv)⟩
    checked (by omega) two

/-- A direct prefix check or the four-letter catalogue search covers one shape. -/
def ShapeExcluded (a b d : Nat) : Prop :=
  SplitSections.shard a b d 12 = true ∨
  ∀ i : Fin (Double13.shapeEntries a b d).size, test (Double13.shapeEntries a b d)[i.val] = false

theorem impossible_of_shapes
    (verified : ∀ q ∈ SplitSections.shapes, ShapeExcluded q.1 q.2.1 q.2.2) :
    Double13.ImpossibleRows 13 12 11 := by
  intro xs hc zero one two
  let a := (PackedSections.slice xs (some 0)).length
  let b := (PackedSections.slice xs (some 1)).length
  let d := (PackedSections.slice xs (some 2)).length
  have sum := (PackedSections.subCounts xs).1.trans zero
  change a+b+d=13 at sum
  have bounded (i : Digit) := PackedSections.subcount_le_six Five.Kernel.length_le_eleven_of_seven hc
    (by omega : 12 ≤ symbolCount xs firstSymbol 0) i
  have A : a < 7 := Nat.lt_succ_of_le (bounded 0)
  have B : b < 7 := Nat.lt_succ_of_le (bounded 1)
  have D : d ≤ 6 := bounded 2
  have member : (a,b,d) ∈ SplitSections.shapes := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr A,List.mem_filterMap.mpr ⟨b,List.mem_range.mpr B,?_⟩⟩
    simp [show a+b≤13 by omega,show 13-(a+b)=d by omega,D]
  rcases verified (a,b,d) member with old | fresh
  · have yes := SplitSections.plan_complete_in PackedAdj.adj PackedAdj.Native.sound hc
      (fun w _ => BitSearch.in_whole w) (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl d)
      (show 12 ≤ symbolCount xs firstSymbol 1 by omega) two
    simp [SplitSections.shard,yes] at old
  · exact impossible_of_representation hc (Double13.represented_by_shape hc rfl rfl rfl) fresh
      (by omega) two

end EditCode.Row12
