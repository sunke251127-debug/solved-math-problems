import SplitWide

/-! Leaf counts for the direct proof. Removing all leaves of the centre
and the exterior endpoint from a witness patch leaves a cover. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def leaves (E : Fam α) (T : Finset α) (i : α) :=
  (row E T i).filter fun x => (nbr E x).card ≤ 1

def leafCount (E : Fam α) (T : Finset α) (i : α) : ℚ := (leaves E T i).card

def subsidy (E : Fam α) (T : Finset α) (i j : α) : ℚ :=
  (1 / (T.card:ℚ))*(diff E T i j + leafCount E T i)

theorem node_eq (a : y ∈ leaves E T i) (b : j ∈ nbr E y) : i = j :=
  card_le_one.mp (mem_filter.mp a).2 i (adjacency.mp (mem_sdiff.mp (mem_filter.mp a).1).1) j b

theorem leaves_sub (E : Fam α) (T : Finset α) (i : α) : leaves E T i ⊆ row E T i :=
  filter_subset _ _

theorem leaf_diff (n : i ≠ j) : leaves E T i ⊆ row E T i \ row E T j :=
  fun _ m => mem_sdiff.mpr ⟨leaves_sub _ _ _ m, fun a =>
    n (node_eq m (adjacency.mp (mem_sdiff.mp a).1))⟩

theorem leaf_cover (c : PairCover E T) (w : Tests E C) (p : {i,y} ∈ E) :
    Meets E (patch C {i,y} \ insert y (leaves E T i)) := by
  have keep : i ∈ patch C {i,y} \ insert y (leaves E T i) := by
    refine mem_sdiff.mpr ⟨mem_union_left _ (by simp),fun b => ?_⟩
    rcases mem_insert.mp b with k|k
    · exact distinct c p k
    · exact distinct c (adjacent.mp (mem_sdiff.mp (leaves_sub _ _ _ k)).1) rfl
  intro e em
  by_cases a : i ∈ e
  · exact ⟨i,a,keep⟩
  have ne : e ≠ {i,y} := fun k => a (k.symm ▸ (by simp : i ∈ ({i,y} : Finset α)))
  obtain ⟨x,m,u⟩ := w.meet _ p _ (mem_erase.mpr ⟨ne,em⟩)
  refine ⟨x,m,mem_sdiff.mpr ⟨mem_union_right _ u,fun b => ?_⟩⟩
  rcases mem_insert.mp b with rfl|b
  · exact disjoint_left.mp (w.avoid _ p) (by simp) u
  obtain ⟨j,_,rfl⟩ := pair_at c em m
  exact a (mem_insert.mpr (Or.inr (mem_singleton.mpr (node_eq b (adjacent.mpr em)))))

theorem leaf_bound (c : PairCover E T) (w : Tests E C) (minT : Minimum E T)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (ym : y ∈ row E T i) :
    (m {i,y}:ℚ) + leafCount E T i + (if y ∈ leaves E T i then 0 else 1) ≤ (s:ℚ)+2 := by
  have p := adjacent.mp (mem_sdiff.mp ym).1
  have l := minT.2 _ (leaf_cover c w p)
  have sub : insert y (leaves E T i) ⊆ patch C {i,y} :=
    insert_subset (mem_union_left _ (by simp)) (fun x xm =>
      nearby w p (by simp : i ∈ ({i,y} : Finset α)) (mem_sdiff.mp (leaves_sub _ _ _ xm)).1)
  have a := card_sdiff_add_card_eq_card sub
  rw [patch_size c w p] at a
  have b := bud _ p
  unfold leafCount
  split
  next h =>
    rw [insert_eq_of_mem h] at a l
    exact_mod_cast (by omega : m {i,y} + (leaves E T i).card + 0 ≤ s+2)
  next h =>
    rw [card_insert_of_notMem h] at a
    exact_mod_cast (by omega : m {i,y} + (leaves E T i).card + 1 ≤ s+2)

theorem leaf_row (c : PairCover E T) (w : Tests E C) (minT : Minimum E T)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (i : α) :
    (∑ y ∈ row E T i, (m {i,y}:ℚ)) ≤
       width E T i*(s+2-width E T i) + (width E T i-leafCount E T i)*(width E T i-1) := by
  have a := sum_le_sum (s:=row E T i) fun y ym => leaf_bound c w minT bud ym
  have diff : (row E T i).filter (fun y => y ∉ leaves E T i) = row E T i \ leaves E T i := by
    ext
    simp
  simp_rw [← ite_not (y := (0:ℚ)) (p := _ ∈ leaves E T i)] at a
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,diff,sum_const,nsmul_eq_mul,
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at a
  have b : ((row E T i \ leaves E T i).card:ℚ) + leafCount E T i = width E T i := by
    unfold width leafCount
    exact_mod_cast card_sdiff_add_card_eq_card (leaves_sub E T i)
  unfold width at *
  linarith

end Screening.Split.Direct
