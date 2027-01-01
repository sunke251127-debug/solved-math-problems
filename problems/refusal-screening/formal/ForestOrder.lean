import ForestCross
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A rooted forest numbered with parents before children counts repetitions at
most once. Sorting the deviations uses the same order for every pair. -/
namespace Screening.Forest
open Finset

variable {V : Type} [DecidableEq V]

theorem overlap (n : ℕ) (S overlap : ℕ → Finset V)
    (in_child : ∀ i < n, overlap i ⊆ S i)
    (in_earlier : ∀ i < n, overlap i ⊆ (range i).biUnion S) :
    ((range n).biUnion S).card + ∑ i ∈ range n, (overlap i).card ≤
      ∑ i ∈ range n, (S i).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i hi => in_child i (Nat.lt_succ_of_lt hi))
      (fun i hi => in_earlier i (Nat.lt_succ_of_lt hi))
    have b := card_le_card (subset_inter (in_child n (Nat.lt_succ_self _))
      (in_earlier n (Nat.lt_succ_self _)))
    have c := card_union_add_card_inter (S n) ((range n).biUnion S)
    rw [sum_range_succ,sum_range_succ,range_add_one,biUnion_insert]
    omega

theorem rooted (n : ℕ) (S : ℕ → Finset V) (parent : ℕ → ℕ) :
    ((range n).biUnion S).card + (∑ i ∈ range n,
      if parent i < i then (S i ∩ S (parent i)).card else 0) ≤
        ∑ i ∈ range n, (S i).card := by
  let F := fun i => if parent i < i then S i ∩ S (parent i) else ∅
  have a : ∀ i < n, F i ⊆ S i := by
    intro i _
    unfold F
    split
    · exact inter_subset_left
    · exact empty_subset _
  have b : ∀ i < n, F i ⊆ (range i).biUnion S := by
    intro i _
    unfold F
    split
    next h => exact fun z hz => mem_biUnion.mpr ⟨parent i,mem_range.mpr h,(mem_inter.mp hz).2⟩
    · exact empty_subset _
  have h := overlap n S F a b
  simpa only [F,apply_ite Finset.card,card_empty] using h

theorem sorted_linear (n : ℕ) (y : ℕ → ℝ)
    (ordered : ∀ i < n, ∀ j < i, y j ≤ y i) :
    (∑ i ∈ range n, ∑ j ∈ range i, |y i-y j|/2) =
    ∑ i ∈ range n, ((i:ℝ)-(n-1:ℝ)/2)*y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (f := fun i => ((i:ℝ)-(↑(n+1 : ℕ)-1:ℝ)/2)*y i),
      ih (fun i hi => ordered i (Nat.lt_succ_of_lt hi))]
    have e : (∑ j ∈ range n, |y n-y j|/2) =
        (n:ℝ)*(y n/2)-(∑ j ∈ range n, y j/2) := by
      calc
        _ = ∑ j ∈ range n, (y n/2-y j/2) := by
          refine sum_congr rfl fun j hj => ?_
          rw [abs_of_nonneg (sub_nonneg.mpr
            (ordered n (Nat.lt_succ_self _) j (mem_range.mp hj)))]
          ring
        _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    rw [e]
    have a : (∑ i ∈ range n, ((i:ℝ)-(↑(n+1 : ℕ)-1:ℝ)/2)*y i) =
        (∑ i ∈ range n, ((i:ℝ)-(n-1:ℝ)/2)*y i) - (∑ i ∈ range n, y i/2) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [a]
    push_cast
    ring

theorem centered_energy (n : ℕ) (x : ℝ) :
    (∑ i ∈ range n, ((i:ℝ)-x)^2) =
    (n:ℝ)*((n:ℝ)^2-1)/12+n*(x-((n:ℝ)-1)/2)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem concentration {a c r : ℝ} (ha : 2*|a| ≤ r-1) (lo : 0 ≤ c) (hi : c ≤ r-1) :
    (|a|+c)^2 ≤ a^2+2*(r-1)*c := by
  linarith only [sq_abs a,mul_le_mul_of_nonneg_right ha lo,mul_le_mul_of_nonneg_right hi lo]

end Screening.Forest
