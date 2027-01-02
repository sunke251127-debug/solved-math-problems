import SplitRates

/-! Forcing shared exterior neighbours pays for the other endpoint. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem inner_cost (c : PairCover E T) (w : Tests E C) (ht : 4 ≤ T.card)
    (em : {i,k} ∈ E) :
    let J := omitted T C {i,k}
    let B := offCover T C {i,k} \ row E T i
    subsidy E T k i ≤ (B.card:ℚ) ∧
    ∀ j ∈ J, (1-1/(T.card:ℚ))*diff E T j i ≤ (B.card:ℚ)-subsidy E T k i := by
  let e : Finset α := {i,k}
  let B := offCover T C e \ row E T i
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  have p : 0 ≤ 1/(T.card:ℚ) := by positivity
  have q : 1/(T.card:ℚ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) tq
  have sub : row E T k \ row E T i ⊆ B :=
    sdiff_subset_sdiff (force w em (by simp : k ∈ ({i,k} : Finset α))) (Subset.refl _)
  have l := leaf_diff (E:=E) (T:=T) (distinct c em).symm
  have d : diff E T k i ≤ (B.card:ℚ) := by unfold diff;exact_mod_cast card_le_card sub
  have ln : leafCount E T k ≤ (B.card:ℚ) := by
    unfold leafCount
    exact_mod_cast card_le_card (l.trans sub)
  have bn : 0 ≤ (B.card:ℚ) := by positivity
  dsimp only
  refine ⟨?_,fun j jm => ?_⟩
  · change subsidy E T k i ≤ (B.card:ℚ)
    unfold subsidy
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*(1/(T.card:ℚ)) by linarith) bn,
      mul_le_mul_of_nonneg_left (add_le_add d ln) p]
  have ne : k ≠ j := by
    intro eq
    exact (mem_sdiff.mp jm).2 (mem_union_left _ (by simp [eq]))
  have dis : Disjoint (row E T j \ row E T i) (leaves E T k) :=
    disjoint_left.mpr fun _ a b => ne (node_eq b
      (adjacency.mp (mem_sdiff.mp (mem_sdiff.mp a).1).1))
  have incl : (row E T j \ row E T i) ∪ leaves E T k ⊆ B :=
    union_subset (sdiff_subset_sdiff (also_force w em jm) (Subset.refl _)) (l.trans sub)
  have a := card_le_card incl
  rw [card_union_of_disjoint dis] at a
  have z : diff E T j i + leafCount E T k ≤ (B.card:ℚ) := by
    unfold diff leafCount
    exact_mod_cast a
  change _ ≤ (B.card:ℚ) - _
  unfold subsidy
  have v : 0 ≤ leafCount E T k := by unfold leafCount; positivity
  linear_combination
    mul_le_mul_of_nonneg_left d p +
    mul_le_mul_of_nonneg_left z (show 0 ≤ 1-1/(T.card:ℚ) by linarith) +
    mul_nonneg (show 0 ≤ 1-2*(1/(T.card:ℚ)) by linarith) v

theorem interior_point {r : Rates} (c : PairCover E T) (w : Tests E C) (ht : 4 ≤ T.card)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (h : admissible r T.card s (row E T i).card)
    (km : k ∈ inside E T i) :
    let X := (row E T i).card
    (m {i,k}:ℚ) + subsidy E T k i ≤ (s:ℚ)+2-width E T i + r.l X +
       ∑ j ∈ absent E T i, if k ∈ absent E T j then
         max 0 (slope r T.card X (diff E T j i) (level E T i j)) else 0 := by
  let X := (row E T i).card
  let e : Finset α := {i,k}
  have em : e ∈ E := adjacent.mp (mem_inter.mp km).1
  have ie : i ∈ e := by simp [e]
  have ke : k ∈ e := by simp [e]
  let J := omitted T C e
  let B := offCover T C e \ row E T i
  have fs : (B.card:ℚ)+width E T i=(offCover T C e).card := by
    unfold B width
    exact_mod_cast card_sdiff_add_card_eq_card (force w em ie (T:=T))
  have a := inner_cost c w ht em
  have sz : J ⊆ (absent E T i).filter (fun j => k ∈ absent E T j) := by
    intro j jm
    have kt : k ∈ T := (mem_inter.mp km).2
    have jt : j ∈ T := (mem_sdiff.mp jm).1
    exact mem_filter.mpr ⟨missing_right w em ie jm,
      (miss_symm kt jt).mp (missing_right w em ke jm)⟩
  have z := distribute (J:=J) (H:=level E T i)
    (F:=fun j => (1-1/(T.card:ℚ))*diff E T j i+r.l X)
    (fun j jm => add_le_add (a.2 j jm) (le_refl (r.l X)))
    (add_nonneg (sub_nonneg.mpr a.1) h.2.2.1) (fun _ jm => level_min w em ie jm)
  dsimp only
  rw [← sum_filter]
  have z' := z.trans (sum_le_sum_of_subset_of_nonneg sz (fun _ _ _ => le_max_left _ _))
  have b := cost c w em (bud _ em)
  change (J.card:ℚ)-((B.card:ℚ)-subsidy E T k i+r.l X) ≤ _ at z'
  change (m e:ℚ) + (offCover T C e).card ≤ (s:ℚ)+2+J.card at b
  unfold slope
  dsimp [X,J,B,e] at fs b z'
  linarith only [b,fs,z']

theorem interior {r : Rates} (c : PairCover E T) (w : Tests E C) (ht : 4 ≤ T.card)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (h : admissible r T.card s (row E T i).card) :
    let X := (row E T i).card
    (∑ k ∈ inside E T i, (m {i,k}:ℚ)) + (∑ k ∈ inside E T i, subsidy E T k i) ≤
      (inside E T i).card*((s:ℚ)+2-width E T i+r.l X) +
       ∑ j ∈ absent E T i, crossings E T i j*
         max 0 (slope r T.card X (diff E T j i) (level E T i j)) := by
  dsimp only
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum fun k km => interior_point c w ht bud h km) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s:=inside E T i) (t:=absent E T i)]
  refine le_of_eq (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_))
  have fil : (inside E T i).filter (fun k => k ∈ absent E T j) = inside E T i ∩ absent E T j := by
    ext
    simp
  rw [← sum_filter,fil,sum_const,nsmul_eq_mul]
  rfl

end Screening.Split.Direct
