import SplitInner
import SplitOuter

/-! The symmetric total is strict on every missing pair. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def adj (E : Fam α) (T : Finset α) (s : ℕ) (i j : α) : ℚ :=
  2*diff E T j i/T.card +
    if j ∈ nbr E i then -diff E T j i
    else 2*benefit E T i j + crossings E T i j - (s+2-width E T i)

def debit (E : Fam α) (T : Finset α) (s : ℕ) (i : α) : ℚ :=
  2*(curve T.card (s+2) (width E T i) - curve T.card (s+2) (best T.card s))/(T.card-1)

def ticket (E : Fam α) (T : Finset α) (s : ℕ) (i j : α) :=
  adj E T s i j + debit E T s i

theorem nonpos (ht : 4 ≤ T.card) (ha : T.card ≤ 2*s) (E : Fam α) (i : α) :
    debit E T s i ≤ 0 := by
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  unfold debit
  have h : curve T.card (s+2) (width E T i) ≤ curve T.card (s+2) (best T.card s) :=
    maximum ht ha _
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem present (ht : 4 ≤ T.card) (ha : T.card ≤ 2*s)
    (e : j ∈ nbr E i) : ticket E T s i j ≤ 0 ∧
      (0 ≤ ticket E T s i j → row E T j ⊆ row E T i) := by
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  have gap : 2/(T.card:ℚ)-1 < 0 := by
    rw [sub_neg, div_lt_iff₀ (by linarith : 0 < (T.card:ℚ))]
    linarith
  have d := nonpos ht ha E i
  have z : ticket E T s i j = (2/(T.card:ℚ)-1)*diff E T j i + debit E T s i := by
    rw [ticket,adj,if_pos e]
    ring
  rw [z]
  constructor
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg gap.le (by unfold diff; positivity)) d
  intro h
  by_contra b
  have pos : 0 < diff E T j i := by
    unfold diff
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp b))
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos gap pos) d).not_ge h

theorem absent_strict (c : PairCover E T) (ht : 4 ≤ T.card)
    (hs : 7*T.card ≤ 4*(s+2)) (it : i ∈ T) (jt : j ∈ T)
    (ij : j ∈ absent E T i) : ticket E T s i j + ticket E T s j i < 0 := by
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  have a : 7*(T.card:ℚ) ≤ 4*((s:ℚ)+2) := by exact_mod_cast hs
  have ph : 0 < (T.card:ℚ)-1 := by linarith
  have ji := (miss_symm it jt).mp ij
  obtain ⟨r0,r1⟩ := basic_bounds c it ij
  obtain ⟨R0,R1⟩ := basic_bounds c jt ji
  have i1 := cross_bd c it jt ij
  have i2 := cross_bd c jt it ji
  have i3 := crossing_bound c it j
  have i4 := crossing_bound c jt i
  have u1 : diff E T i j ≤ width E T i := by
    unfold diff width; exact_mod_cast card_le_card sdiff_subset
  have u2 : diff E T j i ≤ width E T j := by
    unfold diff width; exact_mod_cast card_le_card sdiff_subset
  have price := symmetric_gap (I:=(crossings E T i j+crossings E T j i)/2) tq a
    (show 0 ≤ diff E T i j by unfold diff; positivity)
    (show 0 ≤ diff E T j i by unfold diff; positivity) r0 R0 r1 R1
    (by linarith) (by linarith) (diff_id E T i j) (add_le_add u1 u2)
  have r := rounding ht (show T.card ≤ 2*s by omega)
  have round : (2*((best T.card s:ℚ)-centre T.card (s+2))^2-1/2)/(T.card-1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ph.le
  unfold ticket adj benefit debit
  rw [if_neg (mem_sdiff.mp ij).2,if_neg (mem_sdiff.mp ji).2,curve_eq,curve_eq]
  linear_combination 2*price+2*round

end Screening.Split.Wide
