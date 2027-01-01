import GaugeGame

/-! Every question has a common answer on all but one candidate of the omission family. The total remaining credits, minus one, give an adaptive lower bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {A : Finset (Multiset ℕ)} {F' : Multiset ℕ → ℕ} {H : ℕ → Multiset ℕ}

def Singles (J : Finset ℕ) (H : ℕ → Multiset ℕ) :=
  ∀ m, ∃ i ∈ J, ∃ v, ∀ j ∈ J.erase i, query m (H j)=v

theorem single_on (h : Singles J H) (a : L ⊆ J) (b : L.Nonempty) : Singles L H := by
  intro m
  obtain ⟨i,_,v,y⟩ := h m
  by_cases t : i ∈ L
  · exact ⟨i,t,v,fun j l => y j (erase_subset_erase _ a l)⟩
  obtain ⟨k,u⟩ := b
  refine ⟨k,u,v,fun j l => y j (mem_erase.mpr ?_)⟩
  have q := (mem_erase.mp l).2
  exact ⟨fun d => t (d ▸ q),a q⟩

theorem single_depth (s : Singles J H)
    (a : ∀ i ∈ J, H i ∈ A) (z : Set.InjOn H ↑J) (g : 2≤J.card)
    (l : ∀ i ∈ J, 0<F' (H i)) (p : Search A b F' r) :
    (∑ i ∈ J, F' (H i))+r≤b+1 := by
  induction b generalizing J F' r with
  | zero =>
    obtain ⟨i,u,j,v,d⟩ := one_lt_card.mp g
    exact (d (z u v (p _ (a i u) _ (a j v) (l i u) (l j v)))).elim
  | succ b ih =>
    by_cases small : J.card=2
    · obtain ⟨i,j,h,rfl⟩ := card_eq_two.mp small
      have u : i ∈ ({i,j} : Finset ℕ) := by simp
      have v : j ∈ ({i,j} : Finset ℕ) := by simp
      rw [sum_insert (by simpa using h),sum_singleton]
      exact pair_depth (a i u) (a j v) (fun e => h (z u v e)) p (l i u) (l j v)
    rcases p with p|⟨m,e,w⟩
    · obtain ⟨i,u,j,v,d⟩ := one_lt_card.mp g
      exact (d (z u v (p _ (a i u) _ (a j v) (l i u) (l j v)))).elim
    by_cases R : 0<r
    · have := ih s a z g l (e R)
      omega
    obtain ⟨i,u,v,d⟩ := s m
    have unchanged (j) (t : j ∈ J.erase i) : vote F' m v (H j)=F' (H j) := if_pos (d j t)
    have M : (∑ j ∈ J.erase i, vote F' m v (H j))=∑ j ∈ J.erase i, F' (H j) :=
      sum_congr rfl unchanged
    have B := vote_lower F' m v (H i)
    rw [← sum_erase_add _ _ u]
    by_cases y : 0<vote F' m v (H i)
    · have pos (j) (t : j ∈ J) : 0<vote F' m v (H j) := by
        by_cases c : j=i
        · exact c.symm ▸ y
        rw [unchanged j (mem_erase.mpr ⟨c,t⟩)]
        exact l j t
      have q := ih s a z g pos (w v)
      rw [← sum_erase_add _ _ u,M] at q
      omega
    have h : 2≤(J.erase i).card := by rw [card_erase_of_mem u];omega
    have q := ih (single_on s (erase_subset i J) (card_pos.mp (by omega)))
      (fun j t => a j (mem_erase.mp t).2) (fun _ e _ f => z (mem_erase.mp e).2 (mem_erase.mp f).2)
      h (fun j t => by rw [unchanged j t];exact l j (mem_erase.mp t).2) (w v)
    rw [M] at q
    omega

end Forests
end Hex.Honey
