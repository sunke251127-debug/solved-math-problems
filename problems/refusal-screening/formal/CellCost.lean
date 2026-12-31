import CellRow

/-! Compare arbitrary residual covers with the cost of nested rows.
The input is an actual finite contact graph, represented by its row sets. -/
namespace Screening.Cells
open Finset

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]

def col (I : Finset ι) (S : ι → Finset σ) (j : σ) : ℕ :=
  (I.filter fun x => j ∈ S x).card

def rowCondition (I : Finset ι) (S : ι → Finset σ) : Prop :=
  ∀ i ∈ I, Sparse (other I S (S i)) (fun x => (S x).card) (S i).card

def diagramCost (I : Finset ι) (d : ι → ℕ) : ℕ :=
  (∑ i ∈ I, (d i)^2) + ∑ i ∈ I, ∑ x ∈ I, min (d i) (d x)

def charge (I : Finset ι) (S : ι → Finset σ) (R : ι → σ → Finset ι)
    (C : ι → σ → Finset σ) (i : ι) (j : σ) : ℕ :=
  (S i).card + (col I S j + ((R i j).card + (C i j).card))

variable {I : Finset ι} {S : ι → Finset σ}
  {R : ι → σ → Finset ι} {C : ι → σ → Finset σ}

omit [DecidableEq ι] in
theorem intersections (I : Finset ι) (S : ι → Finset σ) (A : Finset σ) :
    (∑ x ∈ I, (A ∩ S x).card) = ∑ j ∈ A, col I S j := by
  have e (x : ι) : (A ∩ S x).card = ∑ j ∈ A, if j ∈ S x then 1 else 0 := by
    have u : A.filter (fun j => j ∈ S x) = A ∩ S x := by ext; simp
    rw [← sum_filter,u]
    simp
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_filter]; simp [col]

omit [DecidableEq ι] in
theorem common_and_difference (A B : Finset σ) :
    min A.card B.card = (A ∩ B).card + min (A \ B).card (B \ A).card := by
  have g := card_sdiff_add_card_inter A B
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h
  omega

theorem diagram_le_charge (valid : ∀ i ∈ I, CoverRow I S (S i) (R i) (C i))
    (sparse : rowCondition I S) :
    diagramCost I (fun i => (S i).card) ≤
      ∑ i ∈ I, ∑ j ∈ S i, charge I S R C i j := by
  unfold diagramCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  change (S i).card^2 + (∑ x ∈ I, min (S i).card (S x).card)
    ≤ ∑ j ∈ S i, charge I S R C i j
  simp_rw [common_and_difference (S i)]
  unfold charge
  rw [sum_add_distrib, intersections, sum_add_distrib,
      sum_add_distrib (s := S i) (f := col I S)]
  have id : (∑ _j ∈ S i, (S i).card) = (S i).card^2 := by simp [pow_two]
  rw [id]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (pay_differences (valid i hi) (sparse i hi)) _) _

omit [DecidableEq ι] in
theorem condition_of_degrees
    (few : ∀ a b : ℕ, a ≤ b →
       (I.filter fun x => a ≤ (S x).card ∧ (S x).card ≤ b).card ≤ b+1-a+1) :
    rowCondition I S := by
  intro i hi a b lo high
  let T := I.filter fun x => a ≤ (S x).card ∧ (S x).card ≤ b
  let U := (other I S (S i)).filter fun x => a ≤ (S x).card ∧ (S x).card ≤ b
  have sub : U ⊆ T := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have hit : i ∈ T := mem_filter.mpr ⟨hi,lo,high⟩
  have miss : i ∉ U := by simp [U,other]
  have z : U.card < T.card := card_lt_card ⟨sub,fun g => miss (g hit)⟩
  have bnd : T.card ≤ b+1-a+1 := few a b (lo.trans high)
  change U.card ≤ b+1-a
  omega

end Screening.Cells
