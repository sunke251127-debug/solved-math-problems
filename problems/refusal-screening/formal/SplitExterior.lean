import SplitRates

/-! Exterior gain with common denominators, mixed with the bound from leaves. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem upper_ext (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (ym : y ∈ row E T i) :
    (m {i,y}:ℚ) ≤ (s:ℚ)+2-width E T i +
      ∑ j ∈ absent E T i, if y ∈ row E T j then 0 else
        max 0 (1-diff E T j i/level E T i j) := by
  let e : Finset α := {i,y}
  have em : e ∈ E := adjacent.mp (mem_sdiff.mp ym).1
  have ie : i ∈ e := by simp [e]
  let J := omitted T C e
  let O := offCover T C e \ row E T i
  have sub : J ⊆ absent E T i := missing_right w em ie
  have fs : (O.card:ℚ)+width E T i=(offCover T C e).card := by
    unfold O width
    exact_mod_cast card_sdiff_add_card_eq_card (force w em ie (T:=T))
  have diff_le (j : α) (jm : j ∈ J) : diff E T j i ≤ (O.card:ℚ) := by
    unfold diff
    exact_mod_cast card_le_card
      (sdiff_subset_sdiff (also_force w em jm) (Subset.refl (row E T i)))
  have div := distribute diff_le (by positivity) (fun j jm => level_min w em ie jm)
  have z : (J.card:ℚ)-O.card ≤ ∑ j ∈ absent E T i, if y ∈ row E T j then 0 else
        max 0 (1-diff E T j i/level E T i j) := by
    refine le_trans div ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => ?_))
    · refine le_of_eq (sum_congr rfl (fun j jm => ?_))
      rw [if_neg (block w em jm)]
    · split <;> simp
  have h := cost c w em (bud _ em)
  change (J.card:ℚ)-O.card ≤ _ at z
  change (m e:ℚ) ≤ _
  change (m e:ℚ)+(offCover T C e).card ≤ (s:ℚ)+2+J.card at h
  linarith

theorem exterior (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (i : α) :
    (∑ y ∈ row E T i, (m {i,y}:ℚ)) ≤
      width E T i*(s+2-width E T i)+ ∑ j ∈ absent E T i, gain (diff E T i j) (diff E T j i) (level E T i j) := by
  refine le_trans (sum_le_sum fun y ym => upper_ext c w bud (i:=i) (y:=y) ym) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  refine le_of_eq (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_))
  have fil : (row E T i).filter (fun y => y ∉ row E T j) = row E T i \ row E T j := by
    ext
    simp
  simp_rw [← ite_not (y := (0:ℚ)) (p := _ ∈ row E T j)]
  rw [← sum_filter,fil,sum_const,nsmul_eq_mul]
  rfl

theorem to_missing {r : Rates} (c : PairCover E T)
    (it : i ∈ T) (lo : 1 ≤ (row E T i).card)
    (h : admissible r T.card s (row E T i).card) :
    let X := (row E T i).card
    (∑ j ∈ absent E T i, subsidy E T i j) ≤
      (∑ j ∈ absent E T i, r.k X*diff E T i j) +
        (2-r.a X)*((X:ℚ)-1)*leafCount E T i := by
  let X := (row E T i).card
  let R := absent E T i
  let b := (2-r.a X)*((X:ℚ)-1)*leafCount E T i
  have ln : 0 ≤ leafCount E T i := by unfold leafCount; positivity
  have nn : 0 ≤ b := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr (by exact_mod_cast lo))) ln
  change (∑ j ∈ R, subsidy E T i j) ≤ (∑ j ∈ R, r.k X*diff E T i j) + b
  rcases R.eq_empty_or_nonempty with empty|ne
  · simpa [empty] using nn
  have rp : 0 < (R.card:ℚ) := by exact_mod_cast card_pos.mpr ne
  have size : (R.card:ℚ) ≤ (T.card:ℚ)-1 := by
    obtain ⟨j,jm⟩ := ne
    exact (basic_bounds c it jm).2
  have per (j : α) (jm : j ∈ R) :
      R.card*(subsidy E T i j - r.k X*diff E T i j) ≤ b := by
    have n := (mem_erase.mp (mem_sdiff.mp jm).1).1
    have diff_le : leafCount E T i ≤ diff E T i j := by
      unfold leafCount diff
      exact_mod_cast card_le_card (leaf_diff n.symm)
    exact subprice h lo ln diff_le rp.le size
  have a := sum_le_sum per
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at a
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left a rp)

theorem ext_full {r : Rates} (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (minT : Minimum E T) (it : i ∈ T)
    (lo : 1 ≤ (row E T i).card) (h : admissible r T.card s (row E T i).card) :
    let X := (row E T i).card
    2*(∑ y ∈ row E T i, (m {i,y}:ℚ)) + (∑ j ∈ absent E T i, subsidy E T i j) ≤
      2*width E T i*(s+2-width E T i) + (2-r.a X)*((X:ℚ)-1)*X +
        ∑ j ∈ absent E T i,
          (r.k X*diff E T i j + r.a X*gain (diff E T i j) (diff E T j i) (level E T i j)) := by
  have a := mul_le_mul_of_nonneg_left (exterior c w bud i) h.1.le
  have b := mul_le_mul_of_nonneg_left (leaf_row c w minT bud i) (sub_nonneg.mpr h.2.1)
  have u := to_missing c it lo h
  dsimp only at u ⊢
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  rw [← mul_sum] at u
  unfold width at *
  linear_combination a+b+u

end Screening.Split.Direct
