import Long

/-! When all cells touch a terminal and the core is nontrivial,
each core cell can have at most one neighbour outside the core.
This removes the last possible long interface of a sharp system. -/
namespace Hex.Honey.Sector
open Finset
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p r : Pt}

def beside (i j : I) : Prop := i+1=j ∨ j+1=i
instance (i j : I) : Decidable (beside i j) := by unfold beside;infer_instance

set_option maxHeartbeats 3000000 in
theorem direction_test : ∀ d i j k : I, i ≠ j → k ≠ i → k ≠ j →
    (i=d+3 ∨ i=d+4) → (j=d+3 ∨ j=d+4) → k ≠ d → k ≠ d+1 →
    beside i j ∧ ((beside i k ∧ ¬beside j k) ∨ (beside j k ∧ ¬beside i k)) := by
  decide +kernel

theorem at_most_one (a : Q.y=0) (z : Q.z=0) (m : p ∈ Q.core) (t : r ∈ Q.core)
    (h : Adj p r) :
    ((Q.A \ Q.core).filter (Adj p)).card ≤ 1 := by
  have u := Q.csub m
  have n : (Q.tags p).Nonempty := by
    by_contra! e
    have w := (Q.at_layer (n:=0)).mpr ⟨u,by rw [e,card_empty]⟩
    exact notMem_empty _ (card_eq_zero.mp z ▸ w)
  obtain ⟨b,k⟩ := n
  obtain ⟨d,v⟩ := ((Q.regular b).run u (Q.tag.mp k)).2.2
  have side_out (i : I) (mi : p+dir i ∈ Q.A \ Q.core) : i=d+3 ∨ i=d+4 := by
    obtain ⟨mp,np⟩ := mem_sdiff.mp mi
    apply skip_pair _ _ v
    apply adj_free (Q.apart b) i mp
    intro c
    exact np ((Q.retain a mp (Q.tag_eq.mp c).2).mpr ((Q.kept.mp m).2 b k))
  obtain ⟨l,rfl⟩ := h
  have ne (i : I) (g : p+dir i ∈ Q.T.set b) : l ≠ i :=
    fun y => disjoint_left.mp (Q.apart b) (Q.csub t) (y.symm ▸ g)
  rw [card_le_one]
  intro x mx y my
  obtain ⟨sx,i,rfl⟩ := mem_filter.mp mx
  obtain ⟨sy,j,rfl⟩ := mem_filter.mp my
  by_contra diff
  have ij : i ≠ j := fun e => diff (by rw [e])
  obtain ⟨ai,ni⟩ := mem_sdiff.mp sx
  obtain ⟨aj,nj⟩ := mem_sdiff.mp sy
  have li : l ≠ i := fun e => ni (e ▸ t)
  have lj : l ≠ j := fun e => nj (e ▸ t)
  have g := direction_test d i j l ij li lj (side_out _ sx) (side_out _ sy)
  simp only [turn,Bool.and_eq_true,true_bits] at v
  obtain ⟨w,bad⟩ := g (ne _ v.1) (ne _ v.2)
  have ad := (adjacent_dir p i j).mpr w
  rcases bad with ⟨l1,l2⟩|⟨l1,l2⟩
  · have yn : p+dir j ≠ p+dir l := fun e => nj (e.symm ▸ t)
    have f := Q.slim _ ai ni _ aj _ (Q.csub t) ad ((adjacent_dir p i l).mpr l1)
    exact l2 ((adjacent_dir ..).mp (f.resolve_left yn))
  · have xn : p+dir i ≠ p+dir l := fun e => ni (e.symm ▸ t)
    have f := Q.slim _ aj nj _ ai _ (Q.csub t) ad.symm ((adjacent_dir p j l).mpr l1)
    exact l2 ((adjacent_dir ..).mp (f.resolve_left xn))

theorem no_neutral (a : Q.y=0) (z : Q.z=0) (n : 1 < Q.core.card) :
    Q.A.card ≤ 2*Q.core.card := by
  have h : Q.core.Nonempty := card_pos.mp (by omega)
  have bound (p) (m : p ∈ Q.core) : ((Q.A \ Q.core).filter (Adj p)).card ≤ 1 := by
    have ne : (Q.core.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem m];omega)
    obtain ⟨q,t⟩ := ne
    obtain ⟨r,k,g⟩ := (Q.core_flat h).linked.contact m (mem_erase.mp t).2 (mem_erase.mp t).1.symm
    exact Q.at_most_one a z m k g
  have c : Q.A \ Q.core ⊆ Q.core.biUnion (fun p => (Q.A \ Q.core).filter (Adj p)) := by
    intro q m
    obtain ⟨b,w⟩ := mem_sdiff.mp m
    obtain ⟨p,t,v⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub h Q.slim b w)
    exact mem_biUnion.mpr ⟨p,t,mem_filter.mpr ⟨m,v.symm⟩⟩
  have g := (card_le_card c).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [card_sdiff_of_subset Q.csub,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at g
  omega

theorem all_short (b : Q.qnum+4*Q.data.D ≤ 12) (i : Y) : Q.len i ≤ 1 := by
  have cap : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  by_cases a : Q.y=0
  · by_contra! h
    have w : 0 < Q.lines := card_pos.mpr ⟨i,Q.is_long.mpr h⟩
    have r := Q.long_penalty a
    have x := Q.extent_eq a
    have v := Q.core_size a
    have c := Q.area
    have y := Q.no_neutral a (by omega) (by omega)
    omega
  · obtain ⟨u,v,w,f⟩ := Q.double_case a
    have t : Q.len i ≤ Q.A.card := card_le_card (filter_subset ..)
    have := Q.area
    omega
end Hex.Honey.Sector
