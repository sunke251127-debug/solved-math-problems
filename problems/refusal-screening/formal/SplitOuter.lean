import SplitRows

/-! Charging the saving on each exterior edge to omitted cover points. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

omit [LinearOrder α] in
theorem distributed {J : Finset α} {F : α → ℚ} {d r : ℚ}
    (h : ∀ j ∈ J, F j ≤ d) (d0 : 0 ≤ d) (size : (J.card:ℚ) ≤ r) :
    (J.card:ℚ)-d ≤ ∑ j ∈ J, max 0 (1-F j/r) := by
  rcases J.eq_empty_or_nonempty with empty|ne
  · simp [empty,d0]
  have k : 0 < (J.card:ℚ) := by exact_mod_cast card_pos.mpr ne
  have rp := k.trans_le size
  have z : (∑ j ∈ J, F j/r) ≤ d := by
    calc
      _ ≤ ∑ _j ∈ J, d/r := sum_le_sum fun j jm => div_le_div_of_nonneg_right (h j jm) rp.le
      _ ≤ d := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ rp]
        nlinarith only [mul_le_mul_of_nonneg_right size d0]
  refine le_trans ?_ (sum_le_sum (s:=J) (fun j _ => le_max_right (0:ℚ) (1-F j/r)))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem one_outer (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (ym : y ∈ row E T i) :
    (m {i,y}:ℚ) ≤ (s:ℚ)+2-width E T i +
      ∑ j ∈ absent E T i, if y ∈ row E T j then 0 else
        max 0 (1-diff E T j i/misses E T i) := by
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
  have div := distributed diff_le (by positivity) (show (J.card:ℚ) ≤ misses E T i by
    unfold misses; exact_mod_cast card_le_card sub)
  have z : (J.card:ℚ)-O.card ≤ ∑ j ∈ absent E T i, if y ∈ row E T j then 0 else
        max 0 (1-diff E T j i/misses E T i) := by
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

theorem outer (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (i : α) :
    (∑ y ∈ row E T i, (m {i,y}:ℚ)) ≤
      width E T i*(s+2-width E T i)+ ∑ j ∈ absent E T i, benefit E T i j := by
  refine le_trans (sum_le_sum fun y ym => one_outer c w bud (i:=i) (y:=y) ym) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  refine le_of_eq (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_))
  have fil : (row E T i).filter (fun y => y ∉ row E T j) = row E T i \ row E T j := by
    ext
    simp
  simp_rw [← ite_not (y := (0:ℚ)) (p := _ ∈ row E T j)]
  rw [← sum_filter,fil,sum_const,nsmul_eq_mul]
  rfl

end Screening.Split.Wide
