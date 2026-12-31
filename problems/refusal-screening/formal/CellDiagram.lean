import CellLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Pay the uncovered part of each pair by distinct diagonals of
a diagram. Both coordinates in this file start at zero. -/
namespace Screening.Cells
open Finset

variable {ι σ : Type} {J : Finset ι} {d u v paid f : ι → ℕ} {c : ℕ}

def posts (S : Finset σ) (p : σ → ℕ) (v : ℕ) : ℕ :=
  (S.filter fun j => v ≤ p j).card

theorem post_bound (S : Finset σ) (p : σ → ℕ) (n : ℕ) :
    ∑ k ∈ range n, posts S p (k+1) ≤ ∑ j ∈ S, p j := by
  have eq (k : ℕ) : posts S p (k+1) = ∑ j ∈ S, if k+1 ≤ p j then 1 else 0 := by
    rw [← sum_filter]
    simp [posts]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter]
  have sub : (range n).filter (fun k => k+1 ≤ p j) ⊆ range (p j) := by
    intro k h
    exact mem_range.mpr (show k < p j from (mem_filter.mp h).2)
  simpa using card_le_card sub

def diagonal (c : ℕ) (f : ι → ℕ) (w : Σ _ : ι, ℕ) : Σ _ : ℕ, ℕ :=
  ⟨w.2 + (f w.1 - c), w.2 + (c - f w.1)⟩

theorem diag_inj (lab : Labels J d c f) (g : ι → ℕ) :
    Set.InjOn (diagonal c f) (↑(J.sigma fun x => range (g x)) : Set (Σ _ : ι, ℕ)) := by
  rintro ⟨x,k⟩ h ⟨y,l⟩ h' eq
  have a : k+(f x-c) = l+(f y-c) := congrArg Sigma.fst eq
  have b : k+(c-f x) = l+(c-f y) := congrArg (fun w => w.2) eq
  have z : f x = f y := by omega
  have r : x = y := lab.1 (mem_sigma.mp h).1 (mem_sigma.mp h').1 z
  have s : k = l := by omega
  subst y l
  rfl

theorem diagonal_payment (S : Finset σ) (p : σ → ℕ) (lab : Labels J d c f)
    (diff : ∀ x ∈ J, u x + d x = v x + c)
    (enough : ∀ x ∈ J, u x ≤ paid x + posts S p (v x)) :
    (∑ x ∈ J, (min (u x) (v x) - paid x)) ≤ ∑ j ∈ S, p j := by
  classical
  let g := fun x => min (u x) (v x) - paid x
  let n := ∑ x ∈ J, v x
  let Z := (range n).sigma fun k => range (posts S p (k+1))
  have send : ∀ w ∈ J.sigma (fun x => range (g x)), diagonal c f w ∈ Z := by
    rintro ⟨x,k⟩ m
    obtain ⟨hx,hk⟩ := mem_sigma.mp m
    change x ∈ J at hx
    have small : k < min (u x) (v x) - paid x := mem_range.mp hk
    obtain ⟨lo,hi⟩ := lab.2 x hx
    have de := diff x hx
    have en := enough x hx
    have av : v x ≤ n := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hx
    have a : k+(f x-c)+1 ≤ v x := by omega
    have b : k+(c-f x) < posts S p (v x) := by omega
    have le : posts S p (v x) ≤ posts S p (k+(f x-c)+1) :=
      card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,a.trans (mem_filter.mp h).2⟩
    exact mem_sigma.mpr ⟨mem_range.mpr (show k+(f x-c) < n by omega),
      mem_range.mpr (b.trans_le le)⟩
  have w := card_le_card_of_injOn (diagonal c f) send (diag_inj lab g)
  simp only [Z,card_sigma,card_range] at w
  exact w.trans (post_bound S p n)

end Screening.Cells
