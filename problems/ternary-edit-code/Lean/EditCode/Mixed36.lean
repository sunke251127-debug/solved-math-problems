import EditCode.MatrixDominance
import EditCode.Early36Base

namespace EditCode.SplitSections

open ProfileCensus
open MatrixDominance (realize_transform)

abbrev MixedShards := ∀ q ∈ shapes,
    shard q.1 q.2.1 q.2.2 12 = true ∨ shard q.1 q.2.1 q.2.2 13 = true

abbrev DoubleBlocked := ∀ {c : List Word}, ValidCode c →
    symbolCount c firstSymbol 0 = 13 → symbolCount c firstSymbol 1 = 13 →
    11 ≤ symbolCount c firstSymbol 2 → False

private theorem digits3 : ∀ i : Digit, i=0 ∨ i=1 ∨ i=2 := by decide

private abbrev SingleHigh (g : Digit → Nat) :=
  ∃ r, ∀ i, g i = if i=r then 13 else 12

private abbrev DoubleHigh (g : Digit → Nat) :=
  ∃ i j, i ≠ j ∧ g i = 13 ∧ g j = 13

private theorem classify (g : Digit → Nat) (bound : ∀ i, g i ≤ 13)
    (sum : g 0+g 1+g 2 = 37) : SingleHigh g ∨ DoubleHigh g := by
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  by_cases h0 : g 0=13 <;> by_cases h1 : g 1=13 <;> by_cases h2 : g 2=13
  all_goals first
    | exact Or.inr ⟨0,1,by decide,h0,h1⟩
    | exact Or.inr ⟨0,2,by decide,h0,h2⟩
    | exact Or.inr ⟨1,2,by decide,h1,h2⟩
    | exact False.elim (by omega)
    | apply Or.inl; refine ⟨0,?_⟩; intro i; rcases digits3 i with rfl|rfl|rfl <;> simp <;> omega
    | apply Or.inl; refine ⟨1,?_⟩; intro i; rcases digits3 i with rfl|rfl|rfl <;> simp <;> omega
    | apply Or.inl; refine ⟨2,?_⟩; intro i; rcases digits3 i with rfl|rfl|rfl <;> simp <;> omega

private theorem perm_sum (a : Axes) (ha : a ∈ axes) (f : Digit → Nat) :
    f (relabel a 0)+f (relabel a 1)+f (relabel a 2) = f 0+f 1+f 2 := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [relabel] <;> omega

private theorem transformed_rows (m : Matrix3) (a : Axes) (ha : a ∈ axes) (t : Bool) (i : Digit) :
    RowSum (transform m a t) i = (if t then ColSum m else RowSum m) (relabel a i) := by
  cases t with
  | false => exact perm_sum a ha (fun j => m (relabel a i) j)
  | true => exact perm_sum a ha (fun j => m j (relabel a i))

private theorem twice_zero (verified : MixedShards) {c : List Word} (hc : ValidCode c)
    (h0 : symbolCount c firstSymbol 0 = 13) (h1 : symbolCount c firstSymbol 1 = 13)
    (h2 : 11 ≤ symbolCount c firstSymbol 2) : False := by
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
  have forbidden (one : Nat) (hA : one ≤ 13) (hB : 23-one ≤ 11)
      (check : shard a b d one = true) : False := by
    have yes := plan_complete_in PackedAdj.adj PackedAdj.Native.sound hc
      (fun w _ => BitSearch.in_whole w) (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl d)
      (show one ≤ symbolCount c firstSymbol 1 by omega) (show 23-one ≤ symbolCount c firstSymbol 2 by omega)
    simp [shard,yes] at check
  rcases verified _ member with h|h
  · exact forbidden 12 (by decide) (by decide) h
  · exact forbidden 13 (by decide) (by decide) h

theorem doubleBlocked_of_mixed (verified : MixedShards) : DoubleBlocked := twice_zero verified

private theorem double_excluded (verified : DoubleBlocked) {xs : List Word} (hv : ValidCode xs)
    (len : xs.length = 37) (t : Bool)
    (heavy : DoubleHigh ((if t then ColSum else RowSum) (endMatrix xs))) : False := by
  obtain ⟨i,j,ne,hi,hj⟩ := heavy
  have axes_pair : ∀ i j : Digit, i ≠ j → ∃ a ∈ axes, relabel a 0=i ∧ relabel a 1=j := by decide
  obtain ⟨a,ha,ai,aj⟩ := axes_pair i j ne
  obtain ⟨ys,hy,hl,hm⟩ := realize_transform a ha t xs hv
  have changeRow (u : Digit) : symbolCount ys firstSymbol u =
      ((if t then ColSum else RowSum) (endMatrix xs)) (relabel a u) := by
    rw [← endMatrix_row,hm,transformed_rows _ a ha t]
    cases t <;> rfl
  have h0 := (changeRow 0).trans (ai ▸ hi)
  have h1 := (changeRow 1).trans (aj ▸ hj)
  exact verified hy h0 h1 (by have := symbolCount_sum ys firstSymbol; omega)

private theorem balanced_subcode {xs : List Word} (hv : ValidCode xs)
    (rows : SingleHigh (RowSum (endMatrix xs))) (cols : SingleHigh (ColSum (endMatrix xs))) :
    ∃ ys : List Word, ValidCode ys ∧ Balanced (endMatrix ys) := by
  obtain ⟨r,rr⟩ := rows
  obtain ⟨s,cc⟩ := cols
  let m := endMatrix xs
  have cap := MatrixDominance.cell_le_six hv (fun j => by rw [cc]; split <;> decide)
  have high : RowSum m r = 13 := by simpa [m] using rr r
  have positive : 0 < m r s := by
    have h0 := cap r 0
    have h1 := cap r 1
    have h2 := cap r 2
    change m r 0 + m r 1 + m r 2 = 13 at high
    change m r 0 ≤ 6 at h0
    change m r 1 ≤ 6 at h1
    change m r 2 ≤ 6 at h2
    rcases digits3 s with rfl|rfl|rfl <;> omega
  let small : Matrix3 := fun i j => m i j - (if i=r ∧ j=s then 1 else 0)
  have le (i j : Digit) : small i j ≤ endMatrix xs i j := Nat.sub_le _ _
  obtain ⟨ys,sub,eq⟩ := MatrixDominance.subcode_of_matrix_le le
  refine ⟨ys,hv.sublist sub,eq ▸ ?_⟩
  constructor
  · intro i
    by_cases e : i=r
    · subst i
      dsimp only [RowSum] at high
      rcases digits3 s with rfl|rfl|rfl <;> simp [RowSum,small] <;> omega
    · have h := rr i
      simp [e] at h
      simpa [RowSum,small,e,m] using h
  · intro j
    by_cases e : j=s
    · subst j
      have h : ColSum m s = 13 := by simpa [m] using cc s
      dsimp only [ColSum] at h
      rcases digits3 r with rfl|rfl|rfl <;> simp [ColSum,small] <;> omega
    · have h := cc j
      simp [e] at h
      simpa [ColSum,small,e,m] using h

/-- Matrix exclusions reduce size 37 to two leading rows of size 13 and an
    additional row of size 11. -/
theorem upper36_of_doubleBlocked (no14 : FixedSection.Section15.Native.ExcludesOn36 14)
    (verified : DoubleBlocked)
    (matrix : ∀ ys : List Word, ValidCode ys → ¬Balanced (endMatrix ys))
    (c : List Word) (hc : ValidCode c) : c.length ≤ 36 := by
  apply Nat.le_of_not_gt
  intro large
  let xs := c.take 37
  have hv := hc.take 37
  have len : xs.length = 37 := by simp [xs,List.length_take,Nat.min_eq_left (by omega : 37 ≤ c.length)]
  have cap {vs : List Word} (hy : ValidCode vs) (hl : vs.length = 37) (i : Digit) :
      symbolCount vs firstSymbol i ≤ 13 := by
    have := lift_section_cap firstSymbol (size := 36) (k := 14) (by decide)
      (FixedSection.Section15.Native.cap14_of_exclusion no14) hy (by omega) i
    omega
  have row (i : Digit) : RowSum (endMatrix xs) i ≤ 13 := by rw [endMatrix_row]; exact cap hv len i
  have col (j : Digit) : ColSum (endMatrix xs) j ≤ 13 := by
    let a : Axes := (0,1,2)
    have ha : a ∈ axes := by decide
    have id (i : Digit) : relabel a i = i := (by decide : ∀ i : Digit, relabel (0,1,2) i = i) i
    obtain ⟨ys,hy,hl,hm⟩ := realize_transform a ha true xs hv
    have upper := cap hy (hl.trans len) j
    rw [← endMatrix_row,hm,transformed_rows _ a ha true,id] at upper
    exact upper
  have sumRow : RowSum (endMatrix xs) 0 + RowSum (endMatrix xs) 1 + RowSum (endMatrix xs) 2 = 37 := by
    simpa only [endMatrix_row] using (symbolCount_sum xs firstSymbol).trans len
  have sumCol : ColSum (endMatrix xs) 0 + ColSum (endMatrix xs) 1 + ColSum (endMatrix xs) 2 = 37 := by
    simpa only [endMatrix_col] using (symbolCount_sum xs lastSymbol).trans len
  rcases classify _ row sumRow with hr|hr
  · rcases classify _ col sumCol with hc'|hc'
    · obtain ⟨ys,hy,hm⟩ := balanced_subcode hv hr hc'
      exact matrix ys hy hm
    · exact double_excluded verified hv len true hc'
  · exact double_excluded verified hv len false hr

theorem upper36_of_mixed (no14 : FixedSection.Section15.Native.ExcludesOn36 14)
    (verified : MixedShards)
    (matrix : ∀ ys : List Word, ValidCode ys → ¬Balanced (endMatrix ys))
    (c : List Word) (hc : ValidCode c) : c.length ≤ 36 :=
  upper36_of_doubleBlocked no14 (doubleBlocked_of_mixed verified) matrix c hc

end EditCode.SplitSections
