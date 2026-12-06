import EditCode.Prefix14.Checks

namespace EditCode.PackedSections.Fourteen

def swapDigit (d : Digit) : Digit := if d = 0 then 0 else if d = 1 then 2 else 1

def swapWord (w : Word) : Word :=
  Fin.ofNat 729 ((digits w).foldl (fun n d => 3*n + (swapDigit d).val) 0)

private theorem swap_inj : ∀ i j, swapDigit i = swapDigit j → i = j := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem swap_spec : ∀ w : Word,
    digits (swapWord w) = (digits w).map swapDigit ∧
    label (swapWord w) = (label w).map swapDigit := by decide +kernel

theorem swap_valid {xs : List Word} (hc : ValidCode xs) : ValidCode (xs.map swapWord) := by
  apply List.pairwise_map.mpr
  apply hc.imp
  intro x y h
  simpa only [Compatible,distance,(swap_spec x).1,(swap_spec y).1,
    editDistance_map swapDigit swap_inj] using h

private theorem swap_test : ∀ t u : Label,
    ((t.map swapDigit) == u) = (t == u.map swapDigit) := by
  intro t u
  cases t with
  | none => cases u <;> rfl
  | some i =>
    cases u with
    | none => rfl
    | some j => exact (by decide : ∀ x y : Digit,
        ((some (swapDigit x)) == some y) = (some x == some (swapDigit y))) i j

theorem swap_count (xs : List Word) (t : Label) :
    (slice (xs.map swapWord) t).length = (slice xs (t.map swapDigit)).length := by
  simp [slice,List.filter_map,Function.comp_def,fun w => (swap_spec w).2,swap_test]

def Impossible (a b d : Nat) : Prop := ∀ {xs : List Word}, ValidCode xs →
    a ≤ (slice xs (some 0)).length → b ≤ (slice xs (some 1)).length →
    d ≤ (slice xs (some 2)).length → 22 ≤ (slice xs none).length → False

theorem impossible_of_check {a b d : Nat} (total : a+b+d = 14) (cap : d ≤ 6)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (PackedAdj.adj x) y)
    (ok : check a b = true) : Impossible a b d := by
  intro xs hc ha hb hd hr
  have yes := sorted_complete hc PackedAdj.adj sound ha hb hd hr
  simp [check,show a+b ≤ 14 by omega,show 14-(a+b) = d by omega,cap,yes] at ok

theorem no_fourteen_of_cases
    (small : ∀ {c : List Five.Vertex} {s : Digit},
      c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      7 ≤ (c.filter (fun v => Five.first v == s)).length → c.length ≤ 11)
    (checked : ∀ a b d : Fin 7, a.val + b.val + d.val = 14 → d.val ≤ b.val →
      Impossible a.val b.val d.val)
    {xs : List Word} (hc : ValidCode xs) (hn : xs.length = 36) :
    symbolCount xs firstSymbol 0 ≠ 14 := by
  intro hr
  let ct := fun (ys : List Word) (i : Digit) => (slice ys (some i)).length
  have chooseOrientation : ∃ ys : List Word, ValidCode ys ∧ ys.length = 36 ∧
      symbolCount ys firstSymbol 0 = 14 ∧ ct ys 2 ≤ ct ys 1 := by
    by_cases h : ct xs 2 ≤ ct xs 1
    · exact ⟨xs,hc,hn,hr,h⟩
    · refine ⟨xs.map swapWord,swap_valid hc,by simpa using hn,?_,?_⟩
      · have cnt := (subCounts (xs.map swapWord)).2
        rw [swap_count] at cnt
        change (slice xs none).length + symbolCount (xs.map swapWord) firstSymbol 0 =
          (xs.map swapWord).length at cnt
        have orig := (subCounts xs).2
        simp only [List.length_map] at cnt
        omega
      · change (slice (xs.map swapWord) (some 2)).length ≤ (slice (xs.map swapWord) (some 1)).length
        rw [swap_count,swap_count]
        change ct xs 1 ≤ ct xs 2
        omega
  obtain ⟨ys,hy,hlen,hrow,order⟩ := chooseOrientation
  have cap (t : Digit) : ct ys t ≤ 6 := subcount_le_six small hy (by omega) t
  let A : Fin 7 := ⟨ct ys 0, Nat.lt_succ_of_le (cap 0)⟩
  let B : Fin 7 := ⟨ct ys 1, Nat.lt_succ_of_le (cap 1)⟩
  let D : Fin 7 := ⟨ct ys 2, Nat.lt_succ_of_le (cap 2)⟩
  have total : A.val + B.val + D.val = 14 := (subCounts ys).1.trans hrow
  have hout : 22 ≤ (slice ys none).length := by have := (subCounts ys).2; omega
  exact checked A B D total order hy (Nat.le_refl A.val) (Nat.le_refl B.val)
    (Nat.le_refl D.val) hout

end EditCode.PackedSections.Fourteen
