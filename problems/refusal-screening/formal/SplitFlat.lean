import SplitReceipts
import SplitPairCost

/-! The sole zero of the scalar comparison cannot occur at equality. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem flat_small (h : Covered E T m (T.card+2)) (minT : Minimum E T)
    (t4 : T.card=4) (flat : ∀ i ∈ T, inside E T i=∅ ∧ (row E T i).card=2) :
    Score E T m < target T.card 2 := by
  obtain ⟨C,w,bud⟩ := choose_tests h
  have a (i : α) (it : i ∈ T) : tally E T m i + 2*leafCount E T i ≤ 12 := by
    have b := leaf_row h.shape w minT bud i
    unfold width at b
    rw [tally,(flat i it).1,sum_empty]
    rw [(flat i it).2] at b
    norm_num at b
    linarith
  have b := sum_le_sum a
  rw [sum_add_distrib,twice h.shape,← mul_sum,sum_const,nsmul_eq_mul,t4] at b
  obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by omega)
  have d (j : α) (jm : j ∈ T.erase i) :
      diff E T j i + leafCount E T j ≤ 2 + leafCount E T j := by
    refine add_le_add ?_ le_rfl
    have m := (mem_erase.mp jm).2
    have sub : (row E T j \ row E T i).card ≤ (row E T j).card := card_le_card sdiff_subset
    unfold diff
    exact_mod_cast sub.trans_eq (flat _ m).2
  have v := (support_two h.shape i).trans (add_le_add (le_refl _) (sum_le_sum d))
  have p : (T.erase i).card=3 := by have := card_erase_add_one it; omega
  unfold width at v
  rw [(flat i it).2,sum_add_distrib,sum_const,nsmul_eq_mul,p] at v
  have ln : 0 ≤ leafCount E T i := by unfold leafCount; positivity
  have zn : 0 ≤ ∑ j ∈ T.erase i, leafCount E T j :=
    sum_nonneg fun _ _ => by unfold leafCount; positivity
  rw [← add_sum_erase T (leafCount E T) it] at b
  have z : ((supp E \ T).card:ℚ) + (∑ e ∈ E, (m e:ℚ)) < 31 := by
    norm_num at b v
    linarith
  unfold Score
  rw [t4,show target 4 2=35 by decide]
  have q : (supp E \ T).card + (∑ e ∈ E, m e) < 31 := by exact_mod_cast z
  omega

theorem full_missing (c : PairCover E T) (t4 : T.card=4) (it : i ∈ T)
    (ij : j ∈ absent E T i) (lv : level E T i j=3) :
    inside E T i=∅ := by
  let S := absent E T i ∩ absent E T j
  have sz : S.card = 2 := by
    have q : (S.card:ℚ) + 1 = 3 := lv
    exact_mod_cast (show (S.card:ℚ)=2 by linarith)
  have sub : S ⊆ (absent E T i).erase j := by
    intro u um
    obtain ⟨x,y⟩ := mem_inter.mp um
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp y).1).1,x⟩
  have g := card_le_card sub
  have z := card_erase_add_one ij
  have n := missing_in c it
  apply card_eq_zero.mp
  unfold inside
  omega

theorem spread (c : PairCover E T) (it : i ∈ T) (ij : j ∈ absent E T i)
    (all : ∀ x ∈ T, ∀ y ∈ absent E T x, Exceptional T.card s (row E T x).card
       (row E T y).card (diff E T x y) (diff E T y x) (level E T x y)) :
    T.card=4 ∧ s=2 ∧ ∀ x ∈ T, inside E T x=∅ ∧ (row E T x).card=2 := by
  obtain ⟨t4,s2,xi,_,_,_,lv⟩ := all _ it _ ij
  have empty := full_missing c t4 it ij lv
  refine ⟨t4,s2,fun x xm => ?_⟩
  by_cases n : x=i
  · subst x
    exact ⟨empty,xi⟩
  have a : x ∈ absent E T i := by
    have v : x ∈ T.erase i := mem_erase.mpr ⟨n,xm⟩
    rwa [partition c i,empty,empty_union] at v
  have b := (miss_symm it xm).mp a
  obtain ⟨_,_,xx,_,_,_,z⟩ := all _ xm _ b
  exact ⟨full_missing c t4 xm b z,xx⟩

end Screening.Split.Direct
