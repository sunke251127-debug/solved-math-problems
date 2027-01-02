import SplitThreeRows

/-! Decomposing a graph covered by three vertices into three exterior
rows and at most three internal edges. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

variable {E : Fam α} {T C e : Finset α} {i j k y : α} {m : Finset α → ℕ}

def column (E : Fam α) (T : Finset α) (i : α) : Fam α :=
  (outsideStar E T i).image (fun y => {i,y})

def insideSet (E : Fam α) (i j : α) : Fam α :=
  if {i,j} ∈ E then {{i,j}} else ∅

def total (m : Finset α → ℕ) (F : Fam α) : ℤ := ∑ x ∈ F, (m x:ℤ)

theorem exterior (p : {i,y} ∈ E) (out : y ∉ T) : {i,y} ∈ column E T i := by
  have ymem : y ∈ supp E := mem_biUnion.mpr ⟨_,p,by simp⟩
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ymem,out⟩,p⟩,rfl⟩

theorem internal (p : {i,j} ∈ E) : {i,j} ∈ insideSet E i j := by
  simp [insideSet,p]

theorem split_graph (l : Labels T i j k) (c : PairCover E T) :
    E ⊆ column E T i ∪ column E T j ∪ column E T k ∪
      insideSet E i j ∪ insideSet E i k ∪ insideSet E j k := by
  intro g gm
  obtain ⟨sz,v,vt,vg⟩ := c _ gm
  have d : ∃ u, v ≠ u ∧ g = {v,u} := by
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp sz
    simp only [mem_insert,mem_singleton] at vg
    rcases vg with rfl|rfl
    · exact ⟨_,ne,rfl⟩
    · exact ⟨_,ne.symm,pair_comm _ _⟩
  obtain ⟨u,ne,rfl⟩ := d
  simp only [mem_union]
  by_cases ut : u ∈ T
  · have g' := gm
    rw [pair_comm] at g'
    have f := internal gm
    have g := internal g'
    rw [pair_comm u v] at g
    simp only [l.all,mem_insert,mem_singleton] at vt ut
    rcases vt with rfl|rfl|rfl <;> rcases ut with rfl|rfl|rfl <;> tauto
  · have t := exterior gm ut
    simp only [l.all,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl|rfl <;> tauto

omit [LinearOrder α] in
theorem total_nonneg (m : Finset α → ℕ) (F : Fam α) : 0 ≤ total m F :=
  sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem total_union (m : Finset α → ℕ) (F G : Fam α) :
    total m (F ∪ G) ≤ total m F + total m G := by
  have w : total m (F ∪ G) + total m (F ∩ G) = total m F + total m G :=
    sum_union_inter
  have t := total_nonneg m (F ∩ G)
  omega

theorem column_sum (m : Finset α → ℕ) (E : Fam α) (T : Finset α) (it : i ∈ T) :
    total m (column E T i) = income E T m i := by
  unfold column total income
  apply sum_image
  intro x hx y _ eq
  change ({i,x} : Finset α) = {i,y} at eq
  have d : x ∈ ({i,y} : Finset α) := by rw [← eq]; simp
  have n := (mem_sdiff.mp (mem_filter.mp hx).1).2
  simp only [mem_insert,mem_singleton] at d
  exact d.resolve_left (fun h => n (h ▸ it))

theorem inside_sum (m : Finset α → ℕ) (E : Fam α) (i j : α) :
    total m (insideSet E i j) = if {i,j} ∈ E then (m {i,j}:ℤ) else 0 := by
  unfold total insideSet
  split <;> simp

theorem six_sum (m : Finset α → ℕ) {A B D F G L : Fam α}
    (sub : E ⊆ A ∪ B ∪ D ∪ F ∪ G ∪ L) :
    total m E ≤ total m A + total m B + total m D + total m F + total m G + total m L := by
  have w : total m E ≤ total m (A ∪ B ∪ D ∪ F ∪ G ∪ L) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Int.natCast_nonneg _)
  have a := total_union m A B
  have b := total_union m (A ∪ B) D
  have c := total_union m (A ∪ B ∪ D) F
  have d := total_union m (A ∪ B ∪ D ∪ F) G
  have f := total_union m (A ∪ B ∪ D ∪ F ∪ G) L
  omega

theorem decompose (h : Covered E T m (3+s)) (l : Labels T i j k) :
    (Score E T m:ℤ) ≤ 3 +
      (outsideStar E T i ∪ outsideStar E T j ∪ outsideStar E T k).card +
      income E T m i + income E T m j + income E T m k +
      (if {i,j} ∈ E then (m {i,j}:ℤ) else 0) +
      (if {i,k} ∈ E then (m {i,k}:ℤ) else 0) +
      (if {j,k} ∈ E then (m {j,k}:ℤ) else 0) := by
  have z := six_sum m (split_graph l h.shape)
  rw [column_sum m E T l.left,column_sum m E T l.mid,column_sum m E T l.right,
    inside_sum,inside_sum,inside_sum] at z
  have sub := starCover h.shape (Subset.refl T)
  have q : T.biUnion (outsideStar E T) =
      outsideStar E T i ∪ outsideStar E T j ∪ outsideStar E T k := by
    rw [l.all,biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
  rw [q] at sub
  have g := card_le_card sub
  unfold Score
  unfold total at z
  rw [l.size]
  push_cast
  omega

end Screening.Split.Three
