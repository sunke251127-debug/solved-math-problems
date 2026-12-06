import EditCode.MatrixSearch
import EditCode.Section15.LiftedBounds
import EditCode.FiveSevenBridge

namespace EditCode.MatrixDominance

open MatrixSearch (Cell cell group)

private theorem chooseGroups (xs : List Word) (q : Cell → Nat)
    (fits : ∀ t, q t ≤ (group xs t).length) :
    ∃ ys, ys.Sublist xs ∧ ∀ t, (group ys t).length = q t := by
  induction xs generalizing q with
  | nil =>
    exact ⟨[],List.Sublist.refl _,fun t => Nat.le_antisymm (Nat.zero_le _) (fits t)⟩
  | cons w xs ih =>
    by_cases full : q (cell w) = 0
    · have rest (t : Cell) : q t ≤ (group xs t).length := by
        by_cases hit : cell w = t
        · subst t; simp [full]
        · simpa [group, hit] using fits t
      obtain ⟨ys,sub,counts⟩ := ih q rest
      exact ⟨ys,sub.cons _,counts⟩
    · let r (t : Cell) := if cell w = t then q t - 1 else q t
      have rest (t : Cell) : r t ≤ (group xs t).length := by
        by_cases hit : cell w = t
        · subst t
          have f := fits (cell w)
          simp [group] at f ⊢
          simp [r]
          omega
        · simpa [group, r, hit] using fits t
      obtain ⟨ys,sub,counts⟩ := ih r rest
      refine ⟨w :: ys, sub.cons₂ _, ?_⟩
      intro t
      by_cases hit : cell w = t
      · subst t
        have n := counts (cell w)
        simp [r] at n
        simp only [group,List.filter_cons,beq_self_eq_true,if_true,List.length_cons]
        change (group ys (cell w)).length + 1 = q (cell w)
        omega
      · simpa [group,hit,r] using counts t

/-- Every smaller array of endpoint-cell quotas occurs exactly in a subcode. -/
theorem subcode_of_matrix_le {m : Matrix3} {xs : List Word}
    (h : ∀ i j, m i j ≤ endMatrix xs i j) :
    ∃ ys, ys.Sublist xs ∧ endMatrix ys = m := by
  obtain ⟨ys,sub,tally⟩ := chooseGroups xs (fun t => m t.1 t.2)
    (fun t => by rw [MatrixSearch.group_length]; exact h t.1 t.2)
  refine ⟨ys,sub,?_⟩
  funext i j
  simpa only [MatrixSearch.group_length] using tally (i,j)

/-- When all columns have at least twelve words, seven in one cell would force
    its column to have at most eleven. -/
theorem cell_le_six {xs : List Word} (hc : ValidCode xs)
    (lower : ∀ j, 12 ≤ ColSum (endMatrix xs) j) (i j : Digit) :
    endMatrix xs i j ≤ 6 := by
  apply Nat.le_of_not_gt
  intro large
  have seven : 7 ≤ ((colProjection xs j).filter (fun v => Five.first v == i)).length := by
    rw [projected_first_count]; omega
  have short := Five.Kernel.length_le_eleven_of_seven (colProjection_valid hc j) seven
  have long := lower j
  rw [endMatrix_col] at long
  simp only [colProjection,List.length_map] at short
  change 12 ≤ (symbolSection xs lastSymbol j).length at long
  omega

open ProfileCensus

private theorem cases3 : ∀ i : Digit, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private def inv (a : Axes) (d : Digit) : Digit :=
  if relabel a 0 = d then 0 else if relabel a 1 = d then 1 else 2

private theorem inv_spec : ∀ a ∈ axes, ∀ x i, inv a x = i ↔ x = relabel a i := by decide

private def move (a : Axes) (t : Bool) (w : Word) : Word :=
  let xs := if t then (digits w).reverse else digits w
  Fin.ofNat 729 (xs.foldl (fun n d => 3*n+(inv a d).val) 0)

set_option maxRecDepth 20000 in
private theorem encoding_correct : ∀ a ∈ axes, ∀ (t : Bool) (w : Word),
    digits (move a t w) = (if t then (digits w).reverse else digits w).map (inv a) ∧
    firstSymbol (move a t w) = inv a (if t then lastSymbol w else firstSymbol w) ∧
    lastSymbol (move a t w) = inv a (if t then firstSymbol w else lastSymbol w) := by
  native_decide

private theorem move_valid (a : Axes) (ha : a ∈ axes) (t : Bool) {xs : List Word}
    (hv : ValidCode xs) : ValidCode (xs.map (move a t)) := by
  have inj (x y : Digit) (e : inv a x = inv a y) : x=y :=
    ((inv_spec a ha x _).1 e).trans (((inv_spec a ha y _).1 rfl).symm)
  apply List.pairwise_map.mpr
  apply hv.imp
  intro x y h
  cases t <;> simpa only [Compatible,distance,(encoding_correct a ha _ x).1,
    (encoding_correct a ha _ y).1,Bool.false_eq_true,if_false,if_true,
    editDistance_map (inv a) inj, editDistance_reverse] using h

private theorem cell_cons (w : Word) (xs : List Word) (i j : Digit) :
    endMatrix (w :: xs) i j = endMatrix xs i j +
      (if firstSymbol w = i ∧ lastSymbol w = j then 1 else 0) := by
  by_cases hf : firstSymbol w = i <;> by_cases hl : lastSymbol w = j <;>
    simp [endMatrix,symbolCount,symbolSection,hf,hl]

private theorem move_matrix (a : Axes) (ha : a ∈ axes) (t : Bool) (xs : List Word) :
    endMatrix (xs.map (move a t)) = transform (endMatrix xs) a t := by
  induction xs with
  | nil => funext i j; cases t <;> rfl
  | cons w xs ih =>
    funext i j
    have ⟨hf,hl⟩ := (encoding_correct a ha t w).2
    simp only [List.map_cons,cell_cons,ih,hf,hl]
    cases t <;> simp [transform,cell_cons,inv_spec a ha,and_comm]

theorem realize_transform (a : Axes) (ha : a ∈ axes) (t : Bool) (xs : List Word)
    (hv : ValidCode xs) : ∃ ys : List Word, ValidCode ys ∧ ys.length = xs.length ∧
      endMatrix ys = transform (endMatrix xs) a t :=
  ⟨xs.map (move a t), move_valid a ha t hv, by simp, move_matrix a ha t xs⟩

def margin (n : Nat) (k i : Digit) := if i = k then n-26 else 13

private theorem margin_of_counts (g : Digit → Nat) {n : Nat} (hn : n = 38 ∨ n = 39)
    (sum : g 0 + g 1 + g 2 = n) (cap : ∀ i, g i ≤ 13) :
    ∃ k, ∀ i, g i = margin n k i := by
  have c0 := cap 0
  have c1 := cap 1
  have c2 := cap 2
  by_cases z : g 0 < 13
  · refine ⟨0,?_⟩
    intro i
    rcases cases3 i with rfl|rfl|rfl <;> simp [margin] <;> omega
  · by_cases o : g 1 < 13
    · refine ⟨1,?_⟩
      intro i
      rcases cases3 i with rfl|rfl|rfl <;> simp [margin] <;> omega
    · refine ⟨2,?_⟩
      intro i
      rcases cases3 i with rfl|rfl|rfl <;> simp [margin] <;> omega

def table (n : Nat) (r c : Digit) (a b d e : Fin 7) : Matrix3 := fun i j =>
  let f := margin n c 0 - a.val-d.val
  let g := margin n c 1 - b.val-e.val
  match i.val,j.val with
  | 0,0 => a.val
  | 0,1 => b.val
  | 0,_ => margin n r 0 - a.val-b.val
  | 1,0 => d.val
  | 1,1 => e.val
  | 1,_ => margin n r 1 - d.val-e.val
  | _,0 => f
  | _,1 => g
  | _,_ => margin n r 2 - f-g

theorem reconstruct (m : Matrix3) (n : Nat) (r c : Digit)
    (row : ∀ i, RowSum m i = margin n r i) (col : ∀ j, ColSum m j = margin n c j)
    (cap : ∀ i j, m i j ≤ 6) :
    ∃ a b d e : Fin 7, table n r c a b d e = m := by
  let entry (i j : Digit) : Fin 7 := ⟨m i j,Nat.lt_succ_of_le (cap i j)⟩
  refine ⟨entry 0 0, entry 0 1, entry 1 0, entry 1 1, ?_⟩
  funext i j
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have c0 := col 0
  have c1 := col 1
  dsimp only [RowSum,ColSum] at r0 r1 r2 c0 c1
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    dsimp [table,entry] <;> omega

def validTable (n : Nat) (r c : Digit) (m : Matrix3) : Bool :=
  decide ((∀ i, RowSum m i = margin n r i) ∧ (∀ j, ColSum m j = margin n c j) ∧
    (∀ i j, m i j ≤ 6))

def hasShadow (banned : List Corners) (m : Matrix3) : Bool :=
  axes.any fun a => [false,true].any fun t =>
    banned.any fun p => decide (∀ i j, p.matrix i j ≤ transform m a t i j)

/-- A closed finite covering condition for every table of size 38 or 39 with the
    proven margin and cell caps. -/
def Covers (n : Nat) (banned : List Corners) :=
  ∀ (r c : Digit) (a b d e : Fin 7), let m := table n r c a b d e
    validTable n r c m = true → hasShadow banned m = true

theorem upper_of_cover {n : Nat} (hn : n = 38 ∨ n = 39)
    (no14 : FixedSection.Section15.Native.ExcludesOn36 14)
    {banned : List Corners} (coverage : Covers n banned)
    (excluded : ∀ p ∈ banned, ∀ {ys : List Word}, ValidCode ys → endMatrix ys ≠ p.matrix)
    (xs : List Word) (hc : ValidCode xs) : xs.length < n := by
  apply Nat.lt_of_not_ge
  intro large
  let ys := xs.take n
  have hv : ValidCode ys := hc.take n
  have len : ys.length = n := by simp [ys,List.length_take,Nat.min_eq_left large]
  have first (v : List Word) (valid : ValidCode v) (size : n = v.length) (i : Digit) :
      symbolCount v firstSymbol i ≤ 13 := by
    have h := lift_section_cap firstSymbol (size := 36) (k := 14) (by decide)
      (FixedSection.Section15.Native.cap14_of_exclusion no14) valid (by omega) i
    omega
  have last (i : Digit) : symbolCount ys lastSymbol i ≤ 13 := by
    let a : Axes := (0,1,2)
    have ha : a ∈ axes := by decide
    have hid : ∀ j, relabel a j = j := by decide
    have h := first (ys.map (move a true)) (move_valid a ha true hv) (by simpa using len.symm) i
    rw [← endMatrix_row, move_matrix a ha true ys] at h
    rw [← endMatrix_col]
    simpa only [RowSum, ColSum, transform, if_true, hid] using h
  obtain ⟨r,hr⟩ := margin_of_counts _ hn ((symbolCount_sum ys firstSymbol).trans len)
    (first ys hv len.symm)
  obtain ⟨c,hc'⟩ := margin_of_counts _ hn ((symbolCount_sum ys lastSymbol).trans len) last
  have row (i : Digit) := (endMatrix_row ys i).trans (hr i)
  have col (j : Digit) := (endMatrix_col ys j).trans (hc' j)
  have cap := cell_le_six hv (fun j => by rw [col]; unfold margin; split <;> omega)
  obtain ⟨a,b,d,e,equal⟩ := reconstruct (endMatrix ys) n r c row col cap
  have fit : validTable n r c (table n r c a b d e) = true := by
    rw [equal]; exact decide_eq_true ⟨row,col,cap⟩
  have found := coverage r c a b d e fit
  rw [equal] at found
  obtain ⟨ax,hax,flags⟩ := List.any_eq_true.mp found
  obtain ⟨t,_,items⟩ := List.any_eq_true.mp flags
  obtain ⟨p,hp,dominates⟩ := List.any_eq_true.mp items
  have dom := of_decide_eq_true dominates
  let zs := ys.map (move ax t)
  have valid : ValidCode zs := move_valid ax hax t hv
  have target : ∀ i j, p.matrix i j ≤ endMatrix zs i j := by
    simpa only [zs,move_matrix ax hax t ys] using dom
  obtain ⟨w,sub,matchQuota⟩ := subcode_of_matrix_le target
  exact excluded p hp (valid.sublist sub) matchQuota

end EditCode.MatrixDominance
