import CellGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-! The number of middle vertices in the staircase construction.
On a contact the group size is budget plus two minus both degrees. -/
namespace Screening.Cells
open Finset

def width (b K i : ℕ) : ℕ := min b ((K+1)/2 - i)

def mass (a b K i j : ℕ) : ℕ :=
  if 2*(i+j)<K then K+2-width b K i-width a K j else 0

def fee (b K i j : ℕ) : ℕ := if 2*(i+j)<K then width b K i else 0

def slope (K i j : ℕ) : ℕ := if 2*(i+j)<K then 2*j+1 else 0

theorem width_iff (b K i j : ℕ) : j < width b K i ↔ j < b ∧ 2*(i+j)<K := by
  unfold width
  omega

theorem mass_pos (a b K i j : ℕ) : 0 < mass a b K i j ↔ 2*(i+j)<K := by
  unfold mass width
  split <;> omega

theorem sum_fee (b K i : ℕ) :
    (∑ j ∈ range b, fee b K i j) = ∑ j ∈ range b, slope K i j := by
  have sub : range (width b K i) ⊆ range b := range_mono (min_le_left _ _)
  have short (z : ℕ → ℕ) (off : ∀ j, K ≤ 2*(i+j) → z j = 0) :
      (∑ j ∈ range (width b K i), z j) = ∑ j ∈ range b, z j := by
    refine sum_subset sub ?_
    intro j hj hj'
    apply off
    have := mt (width_iff b K i j).mpr (mt mem_range.mpr hj')
    have p := mem_range.mp hj
    omega
  rw [← short (fee b K i) (fun j h => if_neg (not_lt.mpr h)),
      ← short (slope K i) (fun j h => if_neg (not_lt.mpr h))]
  have eq : (∑ j ∈ range (width b K i), fee b K i j) = (width b K i)^2 := by
    have u : ∀ j ∈ range (width b K i), fee b K i j = width b K i :=
      fun j h => if_pos ((width_iff _ _ _ _).mp (mem_range.mp h)).2
    rw [sum_congr rfl u]
    simp [pow_two]
  rw [eq]
  symm
  have odd (n : ℕ) : (∑ j ∈ range n, (2*j+1)) = n^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  refine Eq.trans (sum_congr rfl ?_) (odd _)
  exact fun j h => if_pos ((width_iff _ _ _ _).mp (mem_range.mp h)).2

theorem mass_cell (a b K i j : ℕ) :
    mass a b K i j + (fee b K i j + fee a K j i) =
    (K-2*(i+j)) + (slope K i j + slope K j i) := by
  unfold mass fee slope width
  rw [Nat.add_comm j i]
  split <;> omega

theorem mass_total (a b K : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b, mass a b K i j) = grid a b K := by
  have flip :
      (∑ i ∈ range a, ∑ j ∈ range b, fee a K j i) =
        (∑ i ∈ range a, ∑ j ∈ range b, slope K j i) := by
    rw [sum_comm, sum_comm (s := range a) (t := range b) (f := fun i j => slope K j i)]
    exact sum_congr rfl (fun j _ => sum_fee _ _ _)
  have z := sum_congr (s₁ := range a) rfl (fun i _ =>
    sum_congr (s₁ := range b) rfl (fun j _ => mass_cell a b K i j))
  simp only [sum_add_distrib] at z
  have same : (∑ i ∈ range a, ∑ j ∈ range b, fee b K i j) =
      ∑ i ∈ range a, ∑ j ∈ range b, slope K i j :=
    sum_congr rfl (fun i _ => sum_fee _ _ _)
  rw [same,flip] at z
  exact Nat.add_right_cancel z

abbrev Crowd (a b K : ℕ) := Σ i : Fin a, Σ j : Fin b, Fin (mass a b K i.val j.val)

theorem crowd_size (a b K : ℕ) : Fintype.card (Crowd a b K) = grid a b K := by
  have row (i : Fin a) :
      (∑ j : Fin b, mass a b K i.val j.val) = ∑ j ∈ range b, mass a b K i.val j :=
    Fin.sum_univ_eq_sum_range _ _
  simp only [Crowd,Fintype.card_sigma,Fintype.card_fin,row]
  rw [← mass_total]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range b, mass a b K i j) a

end Screening.Cells
