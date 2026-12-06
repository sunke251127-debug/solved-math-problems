import EditCode.SplitSections
import EditCode.FiveKernelSeven

namespace EditCode.SplitSections

def plan (a b d one two : Nat) : List Quota :=
  ([(.sub 0,a),(.sub 1,b),(.sub 2,d)] : List Quota).mergeSort
    (fun x y => decide (y.2 ≤ x.2)) ++
  ([(.one,one),(.two,two)] : List Quota).mergeSort (fun x y => decide (y.2 ≤ x.2))

private theorem plan_perm (a b d one two : Nat) :
    (plan a b d one two).Perm [(.sub 0,a),(.sub 1,b),(.sub 2,d),(.one,one),(.two,two)] :=
  List.Perm.append (List.mergeSort_perm _ _) (List.mergeSort_perm _ _)

theorem plan_complete_in (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    {c : List Word} (hc : ValidCode c) {common : Nat} (inside : BitSearch.Contains common c)
    {a b d one two : Nat} (ha : a ≤ (PackedSections.slice c (some 0)).length)
    (hb : b ≤ (PackedSections.slice c (some 1)).length) (hd : d ≤ (PackedSections.slice c (some 2)).length)
    (ho : one ≤ symbolCount c firstSymbol 1) (ht : two ≤ symbolCount c firstSymbol 2) :
    test neighbors (plan a b d one two) common = true := by
  have hp := plan_perm a b d one two
  apply test_complete _ sound _ ((hp.map _).nodup_iff.mpr (show ([.sub 0,.sub 1,.sub 2,.one,.two] : List Label).Nodup by decide)) hc inside
  intro e he
  have h := hp.mem_iff.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [group_sub, group_one, group_two] <;> assumption

def check13 (neighbors : Word → Nat) : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b =>
    let d := 13-(a+b)
    if a+b ≤ 13 && d ≤ 6 then [10,11,12,13].all fun one =>
      !test neighbors (plan a b d one (23-one)) BitSearch.whole
    else true

theorem no_thirteen_of_checked (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    (checked : check13 neighbors = true)
    {c : List Word} (hc : ValidCode c) (hn : c.length = 36)
    (cap : ∀ i, symbolCount c firstSymbol i ≤ 13) : symbolCount c firstSymbol 0 ≠ 13 := by
  intro row
  let a := (PackedSections.slice c (some 0)).length
  let b := (PackedSections.slice c (some 1)).length
  let d := (PackedSections.slice c (some 2)).length
  have st := (PackedSections.subCounts c).1.trans row
  change a+b+d=13 at st
  have bounded (i : Digit) := PackedSections.subcount_le_six Five.Kernel.length_le_eleven_of_seven hc
    (by omega : 12 ≤ symbolCount c firstSymbol 0) i
  have ha : a < 7 := Nat.lt_succ_of_le (bounded 0)
  have hb : b < 7 := Nat.lt_succ_of_le (bounded 1)
  have hd : d ≤ 6 := bounded 2
  let one := symbolCount c firstSymbol 1
  let two := symbolCount c firstSymbol 2
  have sm := symbolCount_sum c firstSymbol
  change symbolCount c firstSymbol 0+one+two = c.length at sm
  have hs : one+two = 23 := by omega
  have h1 : one ≤ 13 := cap 1
  have h2 : two ≤ 13 := cap 2
  have hm : one ∈ [10,11,12,13] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have yes := plan_complete_in neighbors sound hc (fun w _ => BitSearch.in_whole w) (Nat.le_refl a) (Nat.le_refl b)
    (Nat.le_refl d) (Nat.le_refl one) (Nat.le_refl two)
  have result := List.all_eq_true.mp (List.all_eq_true.mp checked a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  have eq : 13-(a+b) = d := by omega
  simp only [show a+b ≤ 13 by omega,decide_true,eq,hd,Bool.true_and,if_true] at result
  have no := List.all_eq_true.mp result one hm
  simp [show 23-one = two by omega,yes] at no

end EditCode.SplitSections
