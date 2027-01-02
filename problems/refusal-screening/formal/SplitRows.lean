import SplitGap
import SplitFilled

/-! Omitted cover vertices and the exterior vertices that they force. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def row (E : Fam α) (T : Finset α) (i : α) := nbr E i \ T
def inside (E : Fam α) (T : Finset α) (i : α) := nbr E i ∩ T
def width (E : Fam α) (T : Finset α) (i : α) : ℚ := (row E T i).card
def diff (E : Fam α) (T : Finset α) (i j : α) : ℚ := (row E T i \ row E T j).card
def misses (E : Fam α) (T : Finset α) (i : α) : ℚ := (absent E T i).card
def crossings (E : Fam α) (T : Finset α) (i j : α) : ℚ :=
  (inside E T i ∩ absent E T j).card
def benefit (E : Fam α) (T : Finset α) (i j : α) :=
  gain (diff E T i j) (diff E T j i) (misses E T i)
def omitted (T : Finset α) (C : Finset α → Finset α) (e : Finset α) :=
  T \ patch C e
def offCover (T : Finset α) (C : Finset α → Finset α) (e : Finset α) :=
  patch C e \ T

theorem adjacency : j ∈ nbr E i ↔ i ∈ nbr E j := by rw [adjacent,adjacent,pair_comm]

theorem miss_symm (it : i ∈ T) (jt : j ∈ T) : j ∈ absent E T i ↔ i ∈ absent E T j := by
  simp only [absent,mem_sdiff,mem_erase,it,jt,adjacency (i:=i) (j:=j),ne_comm]

theorem partition (c : PairCover E T) (i : α) :
    T.erase i = inside E T i ∪ absent E T i := by
  ext j
  have u : j ∈ nbr E i → j ≠ i := fun g => (distinct c (adjacent.mp g)).symm
  simp only [inside,absent,mem_union,mem_inter,mem_sdiff,mem_erase]
  tauto

theorem missing_right (w : Tests E C) (em : e ∈ E) (a : i ∈ e) :
    omitted T C e ⊆ absent E T i := by
  intro j b
  obtain ⟨u,v⟩ := mem_sdiff.mp b
  have n : j ≠ i := fun h => v (mem_union_left _ (h.symm ▸ a))
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨n,u⟩,fun z => v (nearby w em a z)⟩

theorem force (w : Tests E C) (em : e ∈ E) (a : i ∈ e) :
    row E T i ⊆ offCover T C e :=
  sdiff_subset_sdiff (nearby w em a) (Subset.refl _)

theorem also_force (w : Tests E C) (em : e ∈ E) (b : j ∈ omitted T C e) :
    row E T j ⊆ offCover T C e := by
  intro y ym
  obtain ⟨a,n⟩ := mem_sdiff.mp ym
  have jn := (mem_sdiff.mp b).2
  have ne : ({j,y} : Finset α) ≠ e := by
    rintro rfl
    exact jn (mem_union_left _ (by simp))
  obtain ⟨x,xm,xc⟩ := w.meet _ em _ (mem_erase.mpr ⟨ne,adjacent.mp a⟩)
  simp only [mem_insert,mem_singleton] at xm
  rcases xm with rfl|rfl
  · exact (jn (mem_union_right _ xc)).elim
  · exact mem_sdiff.mpr ⟨mem_union_right _ xc,n⟩

theorem block (w : Tests E C) (em : {i,y} ∈ E) (b : j ∈ omitted T C {i,y}) :
    y ∉ row E T j := by
  intro h
  have n : j ∈ nbr E y := adjacency.mp (mem_sdiff.mp h).1
  exact (mem_sdiff.mp b).2 (nearby w em (by simp : y ∈ ({i,y} : Finset α)) n)

theorem cost (c : PairCover E T) (w : Tests E C) (em : e ∈ E)
    (bud : (C e).card + m e ≤ T.card + s) :
    (m e:ℚ)+(offCover T C e).card ≤ (s:ℚ)+2+(omitted T C e).card := by
  have a := card_sdiff_add_card_inter (patch C e) T
  have b := card_sdiff_add_card_inter T (patch C e)
  rw [inter_comm] at b
  have z := patch_size c w em
  unfold offCover omitted
  exact_mod_cast (by omega : m e+(patch C e \ T).card ≤ s+2+(T \ patch C e).card)

theorem cross_bd (c : PairCover E T) (it : i ∈ T) (jt : j ∈ T) (m : j ∈ absent E T i) :
    crossings E T i j + 1 ≤ misses E T j := by
  have hi : i ∈ absent E T j := (miss_symm it jt).mp m
  have sub : inside E T i ∩ absent E T j ⊆ (absent E T j).erase i := by
    intro x xm
    obtain ⟨a,b⟩ := mem_inter.mp xm
    have n : x ≠ i := by
      intro eq
      subst x
      exact distinct c (adjacent.mp (mem_inter.mp a).1) rfl
    exact mem_erase.mpr ⟨n,b⟩
  have h := (card_le_card sub).trans_lt (card_erase_lt_of_mem hi)
  unfold crossings misses
  exact_mod_cast h

theorem support_cover (c : PairCover E T) (i : α) :
    supp E \ T ⊆ row E T i ∪ ((T.erase i).biUnion fun j => row E T j \ row E T i) := by
  intro y m
  by_cases u : y ∈ row E T i
  · exact mem_union_left _ u
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  obtain ⟨e,em,ym⟩ := mem_biUnion.mp a
  obtain ⟨j,_,rfl⟩ := pair_at c em ym
  have z : y ∈ row E T j := mem_sdiff.mpr ⟨adjacency.mp (adjacent.mpr em),n⟩
  have w : j ≠ i := fun e => u (e ▸ z)
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨w,other_side c em n⟩,
    mem_sdiff.mpr ⟨z,u⟩⟩)

theorem support_sum (c : PairCover E T) (i : α) :
    ((supp E \ T).card:ℚ) ≤ width E T i + ∑ j ∈ T.erase i, diff E T j i := by
  have a := (card_le_card (support_cover c i)).trans (card_union_le _ _)
  have v := a.trans (Nat.add_le_add_left card_biUnion_le _)
  unfold width diff
  exact_mod_cast v

theorem diff_id (E : Fam α) (T : Finset α) (i j : α) :
    diff E T i j - diff E T j i = width E T i - width E T j := by
  have a := card_sdiff_add_card_inter (row E T i) (row E T j)
  have b := card_sdiff_add_card_inter (row E T j) (row E T i)
  rw [inter_comm] at b
  rw [sub_eq_sub_iff_add_eq_add]
  unfold width diff
  exact_mod_cast (by omega : (row E T i \ row E T j).card+(row E T j).card =
    (row E T i).card+(row E T j \ row E T i).card)

end Screening.Split.Wide
