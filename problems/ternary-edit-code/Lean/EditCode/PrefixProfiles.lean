import EditCode.PackedSections
import EditCode.FiveBridge

namespace EditCode.PackedSections

def sortedPlan (a b d r : Nat) : List (Label × Nat) :=
  ([(some 0,a),(some 1,b),(some 2,d)] : List (Label × Nat)).mergeSort
    (fun x y => decide (y.2 ≤ x.2)) ++ [(none,r)]

private theorem plan_perm (a b d r : Nat) :
    (sortedPlan a b d r).Perm [(some 0,a),(some 1,b),(some 2,d),(none,r)] :=
  (List.mergeSort_perm _ _).append_right _

theorem sorted_complete {xs : List Word} (hx : ValidCode xs)
    (neighbors : Word → Nat) (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    {a b d r : Nat} (ha : a ≤ (slice xs (some 0)).length)
    (hb : b ≤ (slice xs (some 1)).length) (hd : d ≤ (slice xs (some 2)).length)
    (hr : r ≤ (slice xs none).length) :
    test neighbors (sortedPlan a b d r) BitSearch.whole = true := by
  have hp := plan_perm a b d r
  apply test_complete _ sound _ ((hp.map _).nodup_iff.mpr (by simp)) hx
    (fun w _ => BitSearch.in_whole w)
  intro e he
  have hs := hp.mem_iff.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> assumption

theorem subCounts (xs : List Word) :
    (slice xs (some 0)).length + (slice xs (some 1)).length + (slice xs (some 2)).length =
      symbolCount xs firstSymbol 0 ∧
    (slice xs none).length + symbolCount xs firstSymbol 0 = xs.length := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    have hs : SixSections.second w = 0 ∨ SixSections.second w = 1 ∨ SixSections.second w = 2 :=
      (by decide : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2) _
    rcases hs with hs|hs|hs <;> by_cases h : firstSymbol w = 0 <;>
      simp only [slice,symbolCount,symbolSection] at ih ⊢ <;>
      simp [List.filter_cons,label,h,hs] at * <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem tail_first : ∀ w : Word, Five.first (tailIndex w) = SixSections.second w := by decide

theorem row_subcount (xs : List Word) (t : Digit) :
    ((rowProjection xs 0).filter (fun w => Five.first w == t)).length =
      (slice xs (some t)).length := by
  simp only [rowProjection, slice, symbolSection, List.filter_map, List.filter_filter, List.length_map]
  congr 1
  apply List.filter_congr
  intro w _
  by_cases h : firstSymbol w = 0 <;>
    simp [Function.comp_def,tail_first,label,h]

/-- A row with at least twelve words has at most six words with any given second digit. -/
theorem subcount_le_six
    (small : ∀ {c : List Five.Vertex} {s : Digit},
      c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      7 ≤ (c.filter (fun v => Five.first v == s)).length → c.length ≤ 11)
    {xs : List Word} (hc : ValidCode xs) (hr : 12 ≤ symbolCount xs firstSymbol 0)
    (t : Digit) : (slice xs (some t)).length ≤ 6 := by
  apply Nat.le_of_not_gt
  intro h
  have big : 7 ≤ ((rowProjection xs 0).filter (fun w => Five.first w == t)).length := by
    rw [row_subcount]; omega
  have lim := small (rowProjection_valid hc 0) big
  simp only [rowProjection,List.length_map] at lim
  change 12 ≤ (symbolSection xs firstSymbol 0).length at hr
  omega

/-- The first two quotas determine the third by the known exact row size. -/
def zeroRowCheck (neighbors : Word → Nat) (k : Nat) : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b =>
    if a + b ≤ k && k - (a+b) ≤ 6 then
      !test neighbors (sortedPlan a b (k-(a+b)) (36-k)) BitSearch.whole
    else true

theorem no_row_of_check
    (neighbors : Word → Nat) (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    (small : ∀ {c : List Five.Vertex} {s : Digit},
      c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      7 ≤ (c.filter (fun v => Five.first v == s)).length → c.length ≤ 11)
    {k : Nat} (lo : 12 ≤ k) (checked : zeroRowCheck neighbors k = true)
    {xs : List Word} (hc : ValidCode xs) (len : xs.length = 36) :
    symbolCount xs firstSymbol 0 ≠ k := by
  intro row
  let a := (slice xs (some 0)).length
  let b := (slice xs (some 1)).length
  let d := (slice xs (some 2)).length
  have st := subCounts xs
  have sum : a + b + d = k := st.1.trans row
  have rest : 36 - k ≤ (slice xs none).length := by omega
  have cap (i : Digit) := subcount_le_six small hc (by omega) i
  have ha : a < 7 := Nat.lt_succ_of_le (cap 0)
  have hb : b < 7 := Nat.lt_succ_of_le (cap 1)
  have hd : d ≤ 6 := cap 2
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb)
  have yes := sorted_complete hc neighbors sound (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl d) rest
  have sub : k - (a+b) = d := by omega
  simp [show a+b ≤ k by omega, sub, hd, yes] at ok

end EditCode.PackedSections
