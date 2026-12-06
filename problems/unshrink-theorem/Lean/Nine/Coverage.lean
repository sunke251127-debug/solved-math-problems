import Nine.Rows
import Nine.MaskCover
import Nine.Enumeration
import Nine.Certificate

namespace Nine

private structure Ready (m : Nat) (cs : List Triple) where
  row : CheckedRow m
  bits : Nat
  correct : bits = mark cs row.third

private def prepare {m : Nat} (cs : List Triple) (row : CheckedRow m) : Ready m cs :=
  ⟨row, mark cs row.third, rfl⟩

private structure RightSide (m : Nat) (cs : List Triple) where
  b : Triple
  needed : Nat
  rows : List (Ready m cs)

private def rightSide {m : Nat} (cs : List Triple) (rows : List (Ready m cs))
    (b : Triple) : RightSide m cs :=
  ⟨b, mark cs (fun c => decide (b.z ≤ c.x)), rows.filter (fun r => r.row.second b)⟩

private def pairOK {m : Nat} {cs : List Triple} (a : Triple) (s : RightSide m cs) : Bool :=
  if a.z ≤ s.b.x then
    s.needed == 0 || (s.needed &&& unionMarks (s.rows.filter (fun r => r.row.first a))
      (fun r => r.bits)) == s.needed
  else true

/-- Each row's third-triple mask is calculated once for the entire block. -/
def blockOK (m : Nat) (as bs cs : List Triple) (rows : List (CheckedRow m)) : Bool :=
  let ready := rows.map (prepare cs)
  let rights := bs.map (rightSide cs ready)
  as.all fun a => rights.all (pairOK a)

theorem blockOK_sound {m : Nat} {as bs cs : List Triple} {rows : List (CheckedRow m)}
    (h : blockOK m as bs cs rows = true) {a b c : Triple}
    (ha : a ∈ as) (hb : b ∈ bs) (hc : c ∈ cs)
    (hab : a.z ≤ b.x) (hbc : b.z ≤ c.x) :
    Partition (odds m) (a.vals ++ b.vals ++ c.vals) := by
  let ready := rows.map (prepare cs)
  let need := fun c' : Triple => decide (b.z ≤ c'.x)
  let eligible := (ready.filter (fun r => r.row.second b)).filter (fun r => r.row.first a)
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp h a ha)
    (rightSide cs ready b) (List.mem_map_of_mem hb)
  change (if a.z ≤ b.x then (mark cs need == 0 ||
    (mark cs need &&& unionMarks eligible (fun r => r.bits)) == mark cs need)
    else true) = true at hpair
  rw [if_pos hab, Bool.or_eq_true] at hpair
  have ok : (mark cs need &&& unionMarks eligible (fun r => mark cs r.row.third)) =
      mark cs need := by
    rcases hpair with h0 | h1
    · rw [beq_iff_eq.mp h0]; simp
    · have eqf : (fun r : Ready m cs => r.bits) = (fun r => mark cs r.row.third) :=
        funext (fun r => r.correct)
      rw [← eqf]
      exact beq_iff_eq.mp h1
  obtain ⟨r, hr, ht⟩ := covered_by_row ok hc (by exact decide_eq_true hbc)
  have hA := (List.mem_filter.mp hr).2
  have hB := (List.mem_filter.mp (List.mem_filter.mp hr).1).2
  exact join_bags m r.row.ma r.row.mb a.vals b.vals c.vals
    (r.row.first_sound a hA) (r.row.second_sound b hB) (r.row.third_sound c ht)

private def upper (xs : List Triple) : Nat := (xs.map Triple.x).foldr max 0
private def lower (xs : List Triple) : Nat := (xs.map Triple.z).foldr min 149

private theorem le_upper {t : Triple} {xs : List Triple} (h : t ∈ xs) : t.x ≤ upper xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact (ih hm).trans (Nat.le_max_right _ _)

private theorem lower_le {t : Triple} {xs : List Triple} (h : t ∈ xs) : lower xs ≤ t.z := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (ih hm)

private def middle (as bs cs : List Triple) :=
  let lo := lower as
  let hi := upper cs
  bs.filter (fun b => decide (lo ≤ b.x ∧ b.z ≤ hi))

/-- Discard triples which cannot meet the ordering across packet boundaries. -/
private def orderedBlock (m : Nat) (as bs cs : List Triple) (rows : List (CheckedRow m)) :=
  let mid := middle as bs cs
  let hi := upper mid
  let lo := lower mid
  blockOK m (as.filter (fun a => decide (a.z ≤ hi))) mid
    (cs.filter (fun c => decide (lo ≤ c.x))) rows

private theorem orderedBlock_sound {m : Nat} {as bs cs : List Triple} {rows : List (CheckedRow m)}
    (h : orderedBlock m as bs cs rows = true) {a b c : Triple}
    (ha : a ∈ as) (hb : b ∈ bs) (hc : c ∈ cs) (hab : a.z ≤ b.x) (hbc : b.z ≤ c.x) :
    Partition (odds m) (a.vals ++ b.vals ++ c.vals) := by
  have hm : b ∈ middle as bs cs := List.mem_filter.mpr
    ⟨hb, decide_eq_true ⟨(lower_le ha).trans hab, hbc.trans (le_upper hc)⟩⟩
  exact blockOK_sound h (List.mem_filter.mpr ⟨ha, decide_eq_true (hab.trans (le_upper hm))⟩)
    hm (List.mem_filter.mpr ⟨hc, decide_eq_true ((lower_le hm).trans hbc)⟩) hab hbc

def checkLayer (m : Nat) (data : String) : Bool :=
  let table := readCertificate m data
  let cap := 2*m+76
  (sumPairs m).all fun st =>
    orderedBlock m (triples cap st.1) (triples cap st.2) (triples cap (m*m-st.1-st.2))
      ((table.getD st []).map (fun masks => prepareRow m masks.1 masks.2))

theorem checkLayer_sound {m : Nat} {data : String} (h : checkLayer m data = true) :
    CoreCase m := by
  apply core_of_blocks
  intro st hst a ha b hb c hc hab hbc
  exact orderedBlock_sound (List.all_eq_true.mp h st hst) ha hb hc hab hbc

end Nine
