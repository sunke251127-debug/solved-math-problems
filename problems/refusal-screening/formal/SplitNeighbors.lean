import SplitAssign

/-! Incidence and neighbour counts for the extra events. The deficit
of a point refers only to its missing neighbours in the cover. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}

def nbr (E : Fam α) (x : α) := (supp E).filter (fun y => {x,y} ∈ E)
def absent (E : Fam α) (T : Finset α) (x : α) := T.erase x \ nbr E x
def patch (C : Finset α → Finset α) (e : Finset α) := e ∪ C e
def leaders (E : Fam α) (T : Finset α) (C : Finset α → Finset α)
    (e : Finset α) (x : α) := absent E T x ∩ C e

theorem patch_eq (C : Finset α → Finset α) (x y : α) :
    patch C {x,y} = span x y (C {x,y}) := by
  ext a
  simp [patch,span]

theorem adjacent : y ∈ nbr E x ↔ {x,y} ∈ E := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro m
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,m,by simp⟩,m⟩

theorem distinct (c : PairCover E T) (em : {x,y} ∈ E) : x ≠ y := by
  rintro rfl
  have t := (c _ em).1
  simp at t

theorem other_side (c : PairCover E T) (em : {x,y} ∈ E) (n : x ∉ T) : y ∈ T := by
  obtain ⟨a,u,m⟩ := (c _ em).2
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact (n u).elim
  · exact u

theorem by_nbr (c : PairCover E T) (x : α) (q : Finset α → ℚ) :
    (∑ e ∈ incident E x, q e) = ∑ y ∈ nbr E x, q {x,y} := by
  have h : incident E x = (nbr E x).image (fun y => {x,y}) := by
    ext e
    constructor
    · intro m
      obtain ⟨p,n⟩ := mem_filter.mp m
      obtain ⟨y,_,rfl⟩ := pair_at c p n
      exact mem_image.mpr ⟨y,adjacent.mpr p,rfl⟩
    · intro m
      obtain ⟨y,n,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨adjacent.mp n,by simp⟩
  rw [h]
  apply sum_image
  intro a am v _ eq
  have n := distinct c (adjacent.mp am)
  change ({x,a} : Finset α) = {x,v} at eq
  have m : a ∈ ({x,v} : Finset α) := by rw [← eq]; simp
  simpa [n.symm] using m

theorem degree (c : PairCover E T) (x : α) :
    (incident E x).card = (nbr E x).card := by
  have d := by_nbr c x (fun _ => 1)
  simpa using d

theorem patch_size (c : PairCover E T) (w : Tests E C) (m : e ∈ E) :
    (patch C e).card = (C e).card+2 := by
  rw [patch,card_union_of_disjoint (w.avoid _ m),(c _ m).1,Nat.add_comm]

theorem nearby (w : Tests E C) (m : e ∈ E) (xe : x ∈ e) :
    nbr E x ⊆ patch C e := by
  intro y ym
  by_cases n : ({x,y} : Finset α) = e
  · rw [← n]; exact mem_union_left _ (by simp)
  obtain ⟨z,zm,q⟩ := w.meet _ m _ (mem_erase.mpr ⟨n,adjacent.mp ym⟩)
  simp only [mem_insert,mem_singleton] at zm
  rcases zm with rfl|rfl
  · exact (disjoint_left.mp (w.avoid _ m) xe q).elim
  · exact mem_union_right _ q

theorem degree_le (c : PairCover E T) (w : Tests E C) (m : e ∈ E) (xe : x ∈ e) :
    (nbr E x).card ≤ (C e).card+1 := by
  have a : insert x (nbr E x) ⊆ patch C e :=
    insert_subset (mem_union_left _ xe) (nearby w m xe)
  have n : x ∉ nbr E x := fun h => distinct c (adjacent.mp h) rfl
  have b := card_le_card a
  rw [card_insert_of_notMem n,patch_size c w m] at b
  omega

theorem leaders_card (c : PairCover E T) (w : Tests E C) (m : e ∈ E) (xe : x ∈ e) :
    (leaders E T C e x).card + (T \ patch C e).card = (absent E T x).card := by
  have p : absent E T x \ C e = T \ patch C e := by
    ext j
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      obtain ⟨d,g⟩ := mem_sdiff.mp a
      obtain ⟨n,t⟩ := mem_erase.mp d
      refine mem_sdiff.mpr ⟨t,fun q => ?_⟩
      rcases mem_union.mp q with f | f
      · obtain ⟨y,_,rfl⟩ := pair_at c m xe
        have yj := (mem_insert.mp f).resolve_left n
        have eq := mem_singleton.mp yj
        subst j
        exact g (adjacent.mpr m)
      · exact b f
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      have n : j ≠ x := fun u => b (mem_union_left _ (u ▸ xe))
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨n,a⟩,
        fun q => b (nearby w m xe q)⟩,fun q => b (mem_union_right _ q)⟩
  rw [← p,leaders,Nat.add_comm,card_sdiff_add_card_inter]

end Screening.Split.Ordering
