import EditCode.SplitThirteen
import EditCode.Prefix14.Symmetry
import EditCode.PackedAdjNative

namespace EditCode.SplitSections

open PackedSections.Fourteen (swapWord swapDigit swap_valid)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem swap_first : ∀ w : Word, firstSymbol (swapWord w) = swapDigit (firstSymbol w) := by
  decide +kernel

private theorem swap_first_count (xs : List Word) (i : Digit) :
    symbolCount (xs.map swapWord) firstSymbol i = symbolCount xs firstSymbol (swapDigit i) := by
  have compare : ∀ a b : Digit, (swapDigit a == b) = (a == swapDigit b) := by decide
  simp [symbolCount,symbolSection,List.filter_map,Function.comp_def,swap_first,compare]

/-- Only the two orientations in which first digit 1 is more frequent are
    needed. Simultaneously swapping 1 and 2 exchanges the other two. -/
theorem orient (xs : List Word) (hc : ValidCode xs) (hn : xs.length = 36)
    (hr : symbolCount xs firstSymbol 0 = 13) (cap : ∀ i, symbolCount xs firstSymbol i ≤ 13) :
    ∃ ys : List Word, ValidCode ys ∧ ys.length = 36 ∧ symbolCount ys firstSymbol 0 = 13 ∧
      (∀ i, symbolCount ys firstSymbol i ≤ 13) ∧
      symbolCount ys firstSymbol 2 ≤ symbolCount ys firstSymbol 1 := by
  by_cases already : symbolCount xs firstSymbol 2 ≤ symbolCount xs firstSymbol 1
  · exact ⟨xs,hc,hn,hr,cap,already⟩
  · refine ⟨xs.map swapWord,swap_valid hc,by simpa using hn,?_,?_,?_⟩
    · rw [swap_first_count]; exact hr
    · intro i; rw [swap_first_count]; exact cap _
    · rw [swap_first_count,swap_first_count]
      change symbolCount xs firstSymbol 1 ≤ symbolCount xs firstSymbol 2
      omega

def shard (a b d one : Nat) : Bool :=
  !test PackedAdj.adj (plan a b d one (23-one)) BitSearch.whole

def shapes : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    let d := 13-(a+b)
    if a+b ≤ 13 && d ≤ 6 then some (a,b,d) else none

theorem shape_count : shapes.length = 21 := by decide +kernel

theorem no_thirteen_of_shards
    (checked : ∀ q ∈ shapes, ∀ one ∈ [12,13], shard q.1 q.2.1 q.2.2 one = true)
    {xs : List Word} (hx : ValidCode xs) (hlen : xs.length = 36)
    (hcap : ∀ i, symbolCount xs firstSymbol i ≤ 13) : symbolCount xs firstSymbol 0 ≠ 13 := by
  intro hrow
  obtain ⟨c,hc,hn,row,cap,order⟩ := orient xs hx hlen hrow hcap
  let a := (PackedSections.slice c (some 0)).length
  let b := (PackedSections.slice c (some 1)).length
  let d := (PackedSections.slice c (some 2)).length
  have sum := (PackedSections.subCounts c).1.trans row
  change a+b+d=13 at sum
  have bound (i : Digit) := PackedSections.subcount_le_six Five.Kernel.length_le_eleven_of_seven hc
    (by omega : 12 ≤ symbolCount c firstSymbol 0) i
  have A : a < 7 := Nat.lt_succ_of_le (bound 0)
  have B : b < 7 := Nat.lt_succ_of_le (bound 1)
  have D : d ≤ 6 := bound 2
  have q : (a,b,d) ∈ shapes := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr A,List.mem_filterMap.mpr ⟨b,List.mem_range.mpr B,?_⟩⟩
    simp [show a+b ≤ 13 by omega,show 13-(a+b)=d by omega,D]
  let one := symbolCount c firstSymbol 1
  let two := symbolCount c firstSymbol 2
  have total := symbolCount_sum c firstSymbol
  change symbolCount c firstSymbol 0+one+two=c.length at total
  change two ≤ one at order
  have h1 : one ≤ 13 := cap 1
  have mem : one ∈ [12,13] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have yes := plan_complete_in PackedAdj.adj PackedAdj.Native.sound hc (fun w _ => BitSearch.in_whole w)
    (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl d) (Nat.le_refl one) (Nat.le_refl two)
  have no := checked _ q _ mem
  simp [shard,show 23-one = two by omega,yes] at no

end EditCode.SplitSections
