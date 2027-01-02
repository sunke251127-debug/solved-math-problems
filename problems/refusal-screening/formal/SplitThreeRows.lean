import SplitThreeWitness
import SplitThreeEdges

/-! From edge witnesses to bounds on row sums and single internal edges. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

variable {E : Fam α} {T C e : Finset α} {i j k y : α} {m : Finset α → ℕ}

def income (E : Fam α) (T : Finset α) (m : Finset α → ℕ) (i : α) : ℤ :=
  ∑ y ∈ outsideStar E T i, (m {i,y} : ℤ)

def tick (U : Finset α) (y : α) : ℤ := if y ∈ U then 1 else 0

theorem tick_bound (X U : Finset α) : ∑ y ∈ X, tick U y ≤ (U.card:ℤ) := by
  unfold tick
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card (show X.filter (· ∈ U) ⊆ U from fun _ m => (mem_filter.mp m).2)

theorem booked (h : Covered E T m (3+s)) (l : Labels T i j k) (L M N : Finset α)
    (bound : ∀ y v, Saves (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
      ({i,j} ∈ E) ({i,k} ∈ E) ({j,k} ∈ E) y v → v ≤ tick L y + tick M y + tick N y) :
    income E T m i ≤ row s (outsideStar E T i) + L.card + M.card + N.card := by
  have z : ∑ y ∈ outsideStar E T i,
      ((m {i,y}:ℤ)+(outsideStar E T i).card-((s:ℤ)+2)) ≤
        ∑ y ∈ outsideStar E T i, (tick L y + tick M y + tick N y) :=
    sum_le_sum fun y ym => bound _ _ (save_row l h ym)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at z
  unfold income row
  linarith [tick_bound (outsideStar E T i) L,tick_bound (outsideStar E T i) M,
    tick_bound (outsideStar E T i) N]

theorem no_rebate (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∈ E) (q : {i,k} ∈ E) :
    income E T m i ≤ row s (outsideStar E T i) := by
  have a := booked h l ∅ ∅ ∅ (by
    intro y v test
    simpa [Saves,p,q,tick] using test)
  simpa using a

theorem one_rebate (h : Covered E T m (3+s)) (l : Labels T i j k) (p : {i,j} ∈ E) :
    income E T m i ≤ row s (outsideStar E T i) +
      (rebate (outsideStar E T i) (outsideStar E T k)).card := by
  have a := booked h l (rebate (outsideStar E T i) (outsideStar E T k)) ∅ ∅ (by
    intro y v test
    simp [Saves,p] at test
    simp only [tick,notMem_empty,if_false,add_zero]
    split <;> grind)
  simpa using a

theorem union_rebate (h : Covered E T m (3+s)) (l : Labels T i j k) (r : {j,k} ∈ E) :
    income E T m i ≤ row s (outsideStar E T i) +
      (rebate (outsideStar E T i) (outsideStar E T j) ∪
       rebate (outsideStar E T i) (outsideStar E T k)).card := by
  have a := booked h l (rebate (outsideStar E T i) (outsideStar E T j) ∪
      rebate (outsideStar E T i) (outsideStar E T k)) ∅ ∅ (by
    intro y v test
    simp [Saves,r] at test
    simp only [tick,mem_union,notMem_empty,if_false,add_zero]
    split <;> grind)
  simpa using a

theorem all_rebates (h : Covered E T m (3+s)) (l : Labels T i j k) :
    income E T m i ≤ row s (outsideStar E T i) +
      (rebate (outsideStar E T i) (outsideStar E T j)).card +
      (rebate (outsideStar E T i) (outsideStar E T k)).card +
      (special (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)).card := by
  apply booked h l
  intro y v test
  unfold Saves at test
  unfold tick
  split_ifs <;> grind

theorem inside (h : Covered E T m (3+s)) (l : Labels T i j k) (p : {i,j} ∈ E) :
    (m {i,j}:ℤ) ≤ amount s (outsideStar E T i) (outsideStar E T j)
      (internalAdd (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)) ∧
    (({i,k} ∈ E ∨ {j,k} ∈ E) →
      (m {i,j}:ℤ) ≤ amount s (outsideStar E T i) (outsideStar E T j) 0) := by
  obtain ⟨C,cost,dis,f⟩ := h.tests _ p
  have ni : i ∉ C := disjoint_left.mp dis (by simp)
  have nj : j ∉ C := disjoint_left.mp dis (by simp)
  have pair : ({i,j} : Finset α) ⊆ T := by
    intro a b
    simp only [mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact l.left
    · exact l.mid
  have w : outsideStar E T i ∪ outsideStar E T j ⊆ C \ T :=
    union_subset (force_row f ni (Or.inr pair)) (force_row f nj (Or.inr pair))
  have u := card_le_card w
  have v := card_sdiff_add_card_inter C T
  have o : k ∉ ({i,j} : Finset α) := by simp [l.ik.symm,l.jk.symm]
  unfold amount internalAdd
  by_cases a : k ∈ C
  · have g : 0 < (C ∩ T).card := card_pos.mpr ⟨k,mem_inter.mpr ⟨a,l.right⟩⟩
    split <;> omega
  · have g : outsideStar E T k ⊆ C \ T := force_row f a (Or.inl o)
    have d := no_other f ni a (Or.inr o)
    have b := no_other f nj a (Or.inr o)
    refine ⟨?_,fun ct => (ct.elim d b).elim⟩
    split
    · omega
    · rename_i non
      by_cases z : (C \ T).card ≤ (outsideStar E T i ∪ outsideStar E T j).card
      · have eq := eq_of_subset_of_card_le w z
        rw [← eq] at g
        exact (non g).elim
      · omega

end Screening.Split.Three
