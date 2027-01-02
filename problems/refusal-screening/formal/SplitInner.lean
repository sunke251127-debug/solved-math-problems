import SplitRows

/-! Internal savings and crossing counts on missing pairs. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem one_inner (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (km : k ∈ inside E T i) :
    (m {i,k}:ℚ) ≤ (s:ℚ)+2-width E T i-diff E T k i +
       ∑ j ∈ absent E T i, if k ∈ absent E T j then (1:ℚ) else 0 := by
  let e : Finset α := {i,k}
  have em : e ∈ E := adjacent.mp (mem_inter.mp km).1
  have ie : i ∈ e := by simp [e]
  have ke : k ∈ e := by simp [e]
  have sub : row E T k \ row E T i ⊆ offCover T C e \ row E T i :=
    sdiff_subset_sdiff (force w em ke) (Subset.refl _)
  have width_le : diff E T k i + width E T i ≤ (offCover T C e).card := by
    unfold diff width
    exact_mod_cast (Nat.add_le_add_right (card_le_card sub) _).trans_eq
      (card_sdiff_add_card_eq_card (force w em ie))
  have part : omitted T C e ⊆ (absent E T i).filter (fun j => k ∈ absent E T j) := by
    intro j jm
    have kt : k ∈ T := (mem_inter.mp km).2
    have jt : j ∈ T := (mem_sdiff.mp jm).1
    exact mem_filter.mpr ⟨missing_right w em ie jm,
      (miss_symm kt jt).mp (missing_right w em ke jm)⟩
  have h := cost c w em (bud _ em)
  have n := Nat.cast_le (α:=ℚ) |>.mpr (card_le_card part)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (m e:ℚ) ≤ _
  linarith

theorem inner (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (i : α) :
    (∑ k ∈ inside E T i, (m {i,k}:ℚ)) ≤
      (∑ k ∈ inside E T i, ((s:ℚ)+2-width E T i-diff E T k i)) +
       ∑ j ∈ absent E T i, crossings E T i j := by
  refine le_trans (sum_le_sum fun k km => one_inner c w bud (i:=i) (k:=k) km) ?_
  rw [sum_add_distrib,sum_comm (s:=inside E T i) (t:=absent E T i)]
  refine le_of_eq (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_))
  have fil : (inside E T i).filter (fun k => k ∈ absent E T j) = inside E T i ∩ absent E T j := by
    ext
    simp
  rw [← sum_filter,fil,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem crossing_bound (c : PairCover E T) (it : i ∈ T) (j : α) :
    crossings E T i j + misses E T i + 1 ≤ T.card := by
  have q := missing_in c it
  have v : (inside E T i ∩ absent E T j).card ≤ (nbr E i ∩ T).card :=
    card_le_card inter_subset_left
  unfold crossings misses
  exact_mod_cast (by omega :
    (inside E T i ∩ absent E T j).card + (absent E T i).card + 1 ≤ T.card)

theorem basic_bounds (c : PairCover E T) (it : i ∈ T)
    (a : j ∈ absent E T i) :
    0 < misses E T i ∧ misses E T i ≤ (T.card:ℚ)-1 := by
  have q := missing_in c it
  unfold misses
  refine ⟨by exact_mod_cast card_pos.mpr ⟨j,a⟩,?_⟩
  rw [le_sub_iff_add_le]
  exact_mod_cast (by omega : (absent E T i).card+1 ≤ T.card)

end Screening.Split.Wide
