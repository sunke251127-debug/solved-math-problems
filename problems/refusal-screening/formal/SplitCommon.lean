import SplitLeaves

/-! An omitted independent set controls all its pairwise denominators. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def level (E : Fam α) (T : Finset α) (i j : α) : ℚ :=
  ((absent E T i ∩ absent E T j).card:ℚ)+1

theorem level_sym (E : Fam α) (T : Finset α) (i j : α) :
    level E T i j = level E T j i := by rw [level,level,inter_comm]

theorem level_min (w : Tests E C) (em : e ∈ E) (ie : i ∈ e)
    (jm : j ∈ omitted T C e) :
    ((omitted T C e).card:ℚ) ≤ level E T i j := by
  have sub : (omitted T C e).erase j ⊆ absent E T i ∩ absent E T j := by
    intro k km
    obtain ⟨ne,m⟩ := mem_erase.mp km
    obtain ⟨kt,kn⟩ := mem_sdiff.mp m
    refine mem_inter.mpr ⟨missing_right w em ie m,mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨ne,kt⟩,fun a => ?_⟩⟩
    have jn := (mem_sdiff.mp jm).2
    have v : ({j,k} : Finset α) ≠ e := by
      rintro rfl
      exact jn (mem_union_left _ (by simp))
    obtain ⟨u,um,uc⟩ := w.meet _ em _ (mem_erase.mpr ⟨v,adjacent.mp a⟩)
    simp only [mem_insert,mem_singleton] at um
    rcases um with rfl|rfl
    · exact jn (mem_union_right _ uc)
    · exact kn (mem_union_right _ uc)
  have h := card_le_card sub
  have a := card_erase_add_one jm
  unfold level
  exact_mod_cast (by omega : (omitted T C e).card ≤
      (absent E T i ∩ absent E T j).card+1)

omit [LinearOrder α] in
theorem distribute {J : Finset α} {F H : α → ℚ} {d : ℚ}
    (h : ∀ j ∈ J, F j ≤ d) (d0 : 0 ≤ d) (size : ∀ j ∈ J, (J.card:ℚ) ≤ H j) :
    (J.card:ℚ)-d ≤ ∑ j ∈ J, max 0 (1-F j/H j) := by
  rcases J.eq_empty_or_nonempty with empty|ne
  · simp [empty,d0]
  have k : 0 < (J.card:ℚ) := by exact_mod_cast card_pos.mpr ne
  have z : (∑ j ∈ J, F j/H j) ≤ d := by
    calc
      _ ≤ ∑ _j ∈ J, d/J.card :=
        sum_le_sum fun j jm => (div_le_div_of_nonneg_right (h j jm)
          (k.le.trans (size j jm))).trans (div_le_div_of_nonneg_left d0 k (size j jm))
      _ = d := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ k.ne']
  refine le_trans ?_ (sum_le_sum (s:=J) (fun j _ => le_max_right (0:ℚ) (1-F j/H j)))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem cross_sum (c : PairCover E T) (it : i ∈ T) (a : j ∈ absent E T i) :
    crossings E T i j + crossings E T j i + level E T i j ≤ (T.card:ℚ)-1 := by
  have hi : inside E T j ∩ absent E T i ∪ (absent E T i ∩ absent E T j)
      ⊆ (absent E T i).erase j := by
    intro k km
    rcases mem_union.mp km with z|z
    · obtain ⟨u,v⟩ := mem_inter.mp z
      exact mem_erase.mpr ⟨(distinct c (adjacent.mp (mem_inter.mp u).1)).symm,v⟩
    · obtain ⟨u,v⟩ := mem_inter.mp z
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp v).1).1,u⟩
  have d : Disjoint (inside E T j ∩ absent E T i) (absent E T i ∩ absent E T j) :=
    disjoint_left.mpr fun _ m n =>
      (mem_sdiff.mp (mem_inter.mp n).2).2 (mem_inter.mp (mem_inter.mp m).1).1
  have h := card_le_card hi
  rw [card_union_of_disjoint d] at h
  have r := card_erase_add_one a
  have e := crossing_bound c it j
  have u : crossings E T j i + level E T i j ≤ misses E T i := by
    unfold crossings level misses
    exact_mod_cast (by omega : (inside E T j ∩ absent E T i).card +
      ((absent E T i ∩ absent E T j).card+1) ≤ (absent E T i).card)
  linarith

end Screening.Split.Direct
