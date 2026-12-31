import CellCost

/-! Evaluate the Ferrers cost without assuming any ordering on the rows. -/
namespace Screening.Cells
open Finset

def grid (a b K : ℕ) : ℕ := ∑ i ∈ range a, ∑ j ∈ range b, (K-2*(i+j))

theorem grid_row (i n : ℕ) :
    (∑ j ∈ range n, 2*(i+j+1)) = n^2+(2*i+1)*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem grid_one {n b : ℕ} (i K : ℕ) (hn : n ≤ b) :
    n*(K+2) ≤ n^2+(2*i+1)*n + ∑ j ∈ range b, (K-2*(i+j)) := by
  rw [← grid_row]
  have eq : (∑ _j ∈ range n, (K+2)) = n*(K+2) := by simp
  rw [← eq]
  have e : (∑ j ∈ range n, (K-2*(i+j))) ≤ ∑ j ∈ range b, (K-2*(i+j)) :=
    sum_le_sum_of_subset (range_mono hn)
  refine le_trans ?_ (Nat.add_le_add_left e _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by omega

variable {ι : Type} {I : Finset ι} {d : ι → ℕ} {b : ℕ}

theorem diagram_insert [DecidableEq ι] {i : ι} (h : i ∉ I) (lo : ∀ x ∈ I, d i ≤ d x) :
    diagramCost (insert i I) d =
      diagramCost I d + (d i^2+(2*I.card+1)*d i) := by
  have u : (∑ x ∈ I, min (d x) (d i)) = I.card*d i := by
    rw [sum_congr rfl (g := fun _ => d i) (fun x hx => min_eq_right (lo x hx))]
    simp
  have v : (∑ x ∈ I, min (d i) (d x)) = I.card*d i := by
    rw [sum_congr rfl (g := fun _ => d i) (fun x hx => min_eq_left (lo x hx))]
    simp
  simp only [diagramCost,sum_insert h,sum_add_distrib,min_self]
  rw [u,v]
  ring

theorem grid_payment (K : ℕ) (size : ∀ i ∈ I, d i ≤ b) :
    (∑ i ∈ I, d i*(K+2)) ≤ diagramCost I d + grid I.card b K := by
  classical
  induction I using Finset.strongInductionOn
  · rename_i I ih
    rcases I.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨i,hi,low⟩ := exists_min_image I d e
    let J := I.erase i
    have sub : J ⊆ I := erase_subset _ _
    have n : i ∉ J := notMem_erase _ _
    have old := ih J (erase_ssubset hi) (fun x hx => size x (sub hx))
    have add := grid_one J.card K (size i hi)
    have v : ∀ x ∈ J, d i ≤ d x := fun x hx => low x (sub hx)
    have step : grid (J.card+1) b K =
        grid J.card b K + ∑ j ∈ range b, (K-2*(J.card+j)) := sum_range_succ _ _
    have ins : insert i J = I := insert_erase hi
    rw [← ins, sum_insert n,card_insert_of_notMem n,diagram_insert n v,step]
    omega

end Screening.Cells
