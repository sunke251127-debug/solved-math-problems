import SplitFlat

/-! The direct estimate forces every internal pair above the target. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def exception (E : Fam α) (T : Finset α) (s : ℕ) (i j : α) :=
  Exceptional T.card s (row E T i).card (row E T j).card
    (diff E T i j) (diff E T j i) (level E T i j)

theorem at_pair {r : Rates} (c : PairCover E T) (q : Minimum E T)
    (p : Prices r T.card s) (it : i ∈ T) (jm : j ∈ T.erase i) :
    let z := receipt r E T s i j + receipt r E T s j i
    z ≤ 0 ∧ (z=0 → j ∈ absent E T i → exception E T s i j) := by
  dsimp only
  by_cases n : j ∈ nbr E i
  · rw [receipt,receipt,if_pos n,if_pos (adjacency.mp n)]
    exact ⟨by simp,fun _ a => ((mem_sdiff.mp a).2 n).elim⟩
  have jt := (mem_erase.mp jm).2
  have ni := mt adjacency.mpr n
  have ij : j ∈ absent E T i := mem_sdiff.mpr ⟨jm,n⟩
  have x := row_pos c q it
  have y := row_pos c q jt
  have dif := diff_id E T i j
  have u : (row E T i \ row E T j).card ≤ (row E T i).card := card_le_card sdiff_subset
  have v : (row E T j \ row E T i).card ≤ (row E T j).card := card_le_card sdiff_subset
  have eq : (row E T i \ row E T j).card+(row E T j).card =
      (row E T j \ row E T i).card+(row E T i).card := by
    unfold diff width at dif
    rw [sub_eq_sub_iff_add_eq_add] at dif
    rw [Nat.add_comm (row E T j \ row E T i).card]
    exact_mod_cast dif
  let h := (absent E T i ∩ absent E T j).card+1
  have lv : (h:ℚ) = level E T i j := by simp [h,level]
  have d0 : 0 ≤ crossings E T i j := by unfold crossings; positivity
  have D0 : 0 ≤ crossings E T j i := by unfold crossings; positivity
  have link := cross_sum c it ij
  rw [← lv] at link
  have hh : h < T.card := by exact_mod_cast (show (h:ℚ) < T.card by linarith)
  have a := paired p x y u v eq (show 1 ≤ h by unfold h;omega) hh d0 D0 link
  dsimp only at a
  rw [lv] at a
  rw [receipt,receipt,if_neg n,if_neg ni,level_sym E T j i]
  unfold exception diff
  refine ⟨?_,fun z _ => a.2 ?_⟩
  · linarith only [a.1]
  · linarith only [z]

theorem internal_complete {r : Rates} (h : Covered E T m (T.card+s))
    (q : Minimum E T) (ht : 4 ≤ T.card) (hs : 1 ≤ s)
    (p : Prices r T.card s) (score : target T.card s ≤ Score E T m) :
    ∀ i ∈ T, ∀ j ∈ T.erase i, j ∈ nbr E i := by
  let u := fun i j => receipt r E T s i j + receipt r E T s j i
  have ne (i : α) (it : i ∈ T) (j : α) (jm : j ∈ T.erase i) : u i j ≤ 0 :=
    (at_pair h.shape q p it jm).1
  have nonpos (i : α) (it : i ∈ T) : ∑ j ∈ T.erase i, u i j ≤ 0 :=
    sum_nonpos (ne i it)
  have z : (∑ i ∈ T, ∑ j ∈ T.erase i, u i j) = 0 := by
    refine le_antisymm (sum_nonpos nonpos) (le_trans ?_ (total h ht q hs p))
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast score))
  have all (i : α) (it : i ∈ T) (j : α) (jm : j ∈ absent E T i) : exception E T s i j :=
    (at_pair h.shape q p it (mem_sdiff.mp jm).1).2
      ((sum_eq_zero_iff_of_nonpos (ne i it)).mp
        ((sum_eq_zero_iff_of_nonpos nonpos).mp z i it) j (mem_sdiff.mp jm).1) jm
  intro i it j jm
  by_contra a
  obtain ⟨t4,s2,flat⟩ := spread h.shape it (mem_sdiff.mpr ⟨jm,a⟩) all
  subst s
  exact (flat_small h q t4 flat).not_ge score

end Screening.Split.Direct
