import EditCode.MatrixShard
import EditCode.CheapConflict

namespace EditCode.UniformAnchor

open MatrixSearch (cell group)

/-- The 27 words beginning with 02 and ending with 0. -/
def encode (i : Fin 27) : Word := ⟨162 + 3 * i.val, by have := i.isLt; omega⟩
def words := (List.finRange 27).map encode
def third (w : Word) : Digit := Fin.ofNat 3 (w.val / 27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ w : Word, cell w = (0,0) → 162 ≤ w.val → w ∈ words := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem collision : ∀ i j, third (encode i) = third (encode j) →
    close (encode i) (encode j) = true := by decide +kernel

theorem tail_bound {xs : List Word} (hc : ValidCode xs)
    (ht : ∀ w ∈ xs, w ∈ words) : xs.length ≤ 3 := by
  have nd : (xs.map third).Nodup := by
    apply List.pairwise_map.mpr
    apply hc.imp_of_mem
    intro x y hx hy comp same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (ht x hx)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (ht y hy)
    have bad := close_sound (collision i j same)
    rw [fastDistance_eq] at bad
    exact Nat.not_lt_of_ge comp bad
  have cap := Search.length_le_pool (R := fun a b : Digit => a ≠ b)
    (@Ne.symm Digit) (fun _ h => h rfl) (pool := List.finRange 3) nd (by simp)
  simpa using cap

theorem uniform_needs_small_anchor {xs : List Word} (hc : ValidCode xs)
    (hm : endMatrix xs = MatrixShard.uniform) :
    ∃ w ∈ group xs (0,0), w.val < 162 := by
  apply Classical.byContradiction
  intro none
  have short := tail_bound (hc.sublist (List.filter_sublist (p := fun w => cell w == (0,0)))) (by
    intro w hw
    have he := beq_iff_eq.mp (List.mem_filter.mp hw).2
    exact cover w he (Nat.le_of_not_gt (fun h => none ⟨w,hw,h⟩)))
  have eq := MatrixSearch.group_length xs (0,0)
  rw [hm] at eq
  change (group xs (0,0)).length = 4 at eq
  change (group xs (0,0)).length ≤ 3 at short
  omega

theorem uniform_excluded_of_54
    (checks : ∀ w : Word, cell w = (0,0) → w.val < 162 →
      MatrixShard.test MatrixShard.uniform w = false)
    {xs : List Word} (hc : ValidCode xs) : endMatrix xs ≠ MatrixShard.uniform := by
  intro hm
  obtain ⟨someWord,hsome,limit⟩ := uniform_needs_small_anchor hc hm
  let values := (group xs (0,0)).map Fin.val
  have hv : someWord.val ∈ values := List.mem_map.mpr ⟨someWord,hsome,rfl⟩
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.min_mem (List.ne_nil_of_mem hv))
  have mem := List.mem_filter.mp hw
  have atOrigin : cell w = (0,0) := beq_iff_eq.mp mem.2
  have bound : w.val < 162 := eq ▸ Nat.lt_of_le_of_lt (List.min_le_of_mem hv) limit
  have yes := MatrixShard.complete hc mem.1 (by
    intro v hv' he
    change w.val ≤ v.val
    rw [eq]
    exact List.min_le_of_mem (l := values)
      (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv',by simp [he,atOrigin]⟩,rfl⟩))
  rw [hm,checks w atOrigin bound] at yes
  exact Bool.noConfusion yes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem shard_count : ((List.finRange 729).filter (fun w : Word =>
    cell w == (0,0) && decide (w.val < 162))).length = 54 := by decide +kernel

end EditCode.UniformAnchor
