import CellBudget

/-! An unconditional bound when K + 4 ≥ 2(a + b). On each unused
cell the two endpoint degrees sum to at most a + b - 2. -/
namespace Screening.Cells
open Finset

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {I : Finset ι} {U : Finset σ} {S : ι → Finset σ}
    {K : ℕ} {m : ι → σ → ℕ}

omit [DecidableEq ι] in
theorem sum_on_support (sub : ∀ i ∈ I, S i ⊆ U) (v : ι → σ → ℕ) :
    (∑ i ∈ I, ∑ j ∈ U, if j ∈ S i then v i j else 0)
     = ∑ i ∈ I, ∑ j ∈ S i, v i j := by
  apply sum_congr rfl
  intro i hi
  have f : U.filter (fun j => j ∈ S i) = S i := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨sub i hi hj,hj⟩⟩
  rw [← sum_filter,f]

omit [DecidableEq ι] in
theorem balance_grid (sub : ∀ i ∈ I, S i ⊆ U) :
    (∑ i ∈ I, ∑ _j ∈ U, (S i).card) + (∑ _i ∈ I, ∑ j ∈ U, col I S j) =
      ∑ i ∈ I, ∑ _j ∈ S i, (I.card + U.card) := by
  have c := intersections I S U
  have eq : (∑ j ∈ U, col I S j) = ∑ x ∈ I, (S x).card := by
    rw [← c]
    exact sum_congr rfl fun x hx => by rw [inter_eq_right.mpr (sub x hx)]
  simp only [eq,sum_const,nsmul_eq_mul,Nat.cast_id,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem dense_budget (h : Avoids I S m K) (sub : ∀ i ∈ I, S i ⊆ U)
    (big : 2*(I.card+U.card) ≤ K+4) :
    (∑ i ∈ I, ∑ j ∈ S i, m i j) ≤ grid I.card U.card K := by
  obtain ⟨R,C,_,g⟩ := h.reduce
  have step (i : ι) (hi : i ∈ I) (j : σ) (hj : j ∈ U) :
      (if j ∈ S i then m i j else 0) + (I.card+U.card) +
        ((S i).card + col I S j) ≤
      K+2 + (if j ∈ S i then I.card+U.card else 0) := by
    by_cases e : j ∈ S i
    · have q := g i hi j e
      unfold charge at q
      rw [if_pos e,if_pos e]
      omega
    have low : (S i).card < U.card :=
      card_lt_card ⟨sub i hi,fun z => e (z hj)⟩
    have high : col I S j < I.card :=
      card_lt_card ⟨filter_subset _ _,fun z => e (mem_filter.mp (z hi)).2⟩
    rw [if_neg e,if_neg e]
    omega
  have q := sum_le_sum (s := I) (fun i hi =>
    sum_le_sum (s := U) (fun j hj => step i hi j hj))
  simp only [sum_add_distrib] at q
  rw [sum_on_support sub m,balance_grid sub,sum_on_support sub (fun _ _ => I.card+U.card)] at q
  have u := Nat.le_of_add_le_add_right q
  have v := grid_payment (I := I) (d := fun _ => U.card) (b := U.card) K (fun _ _ => le_rfl)
  have e : diagramCost I (fun _ => U.card) = ∑ _i ∈ I, ∑ _j ∈ U, (I.card+U.card) := by
    simp only [diagramCost,min_self,sum_const,nsmul_eq_mul,Nat.cast_id]
    ring
  rw [e] at v
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_add] at u v
  omega

end Screening.Cells
