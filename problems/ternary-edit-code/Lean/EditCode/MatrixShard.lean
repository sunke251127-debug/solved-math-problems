import EditCode.MatrixBits

namespace EditCode.MatrixShard

open MatrixSearch (Cell cell allCells group)

def after (w : Word) := BitSearch.mask (fun v => cell v != cell w || decide (w ≤ v))

/-- The anchor belongs to the code and is the least word in its cell. Its
    quota has already been used, and all other words must be its neighbors. -/
def test (m : Matrix3) (w : Word) :=
  MatrixBits.fill (fun t => m t.1 t.2 - (if t = cell w then 1 else 0)) 9 allCells
    (PackedAdj.adj w &&& after w)

theorem complete {xs : List Word} (hc : ValidCode xs) {w : Word} (hw : w ∈ xs)
    (least : ∀ v ∈ xs, cell v = cell w → w ≤ v) : test (endMatrix xs) w = true := by
  have hp := List.perm_cons_erase hw
  obtain ⟨head,rest⟩ := List.pairwise_cons.mp (hc.perm hp Compatible.symm)
  apply MatrixBits.fill_complete (c := xs.erase w) rest (by decide)
  · intro v hv _
    apply BitSearch.in_inter (PackedAdj.Native.sound (head _ hv))
    apply BitSearch.in_mask
    by_cases hx : cell v = cell w
    · simp [hx,least v (List.mem_of_mem_erase hv) hx]
    · simp [hx]
  · intro t _
    have e := (hp.filter (fun v => cell v == t)).length_eq
    have length := MatrixSearch.group_length xs t
    by_cases ht : t = cell w
    · subst t
      simp only [beq_self_eq_true,List.filter_cons_of_pos,List.length_cons] at e
      simp only [if_true]
      unfold group at length ⊢
      omega
    · have htest : (cell w == t) = false := by simp [Ne.symm ht]
      simp [htest] at e
      simp only [if_neg ht,Nat.sub_zero]
      exact Nat.le_of_eq (length.symm.trans e)

theorem excludes {m : Matrix3} {t : Cell} (positive : 0 < m t.1 t.2)
    (allShards : ∀ w : Word, cell w = t → test m w = false)
    {xs : List Word} (hc : ValidCode xs) : endMatrix xs ≠ m := by
  rintro rfl
  have ne : group xs t ≠ [] := by
    intro h
    have len := MatrixSearch.group_length xs t
    simp [h] at len
    omega
  let values := (group xs t).map Fin.val
  have nonempty : values ≠ [] := by simpa [values] using ne
  obtain ⟨w,hw,small⟩ := List.mem_map.mp (List.min_mem nonempty)
  have hm := List.mem_filter.mp hw
  have cellEq : cell w = t := beq_iff_eq.mp hm.2
  have yes := complete hc hm.1 (by
    intro v hv he
    change w.val ≤ v.val
    rw [small]
    exact List.min_le_of_mem (l := values)
      (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,by simp [he,cellEq]⟩,rfl⟩))
  simp [allShards w cellEq] at yes

def uniform : Matrix3 := fun _ _ => 4

theorem uniform_excluded_of_shards
    (h : ∀ w : Word, cell w = (0,0) → test uniform w = false)
    {xs : List Word} (hc : ValidCode xs) : endMatrix xs ≠ uniform :=
  excludes (t := (0,0)) (by decide) h hc

end EditCode.MatrixShard
