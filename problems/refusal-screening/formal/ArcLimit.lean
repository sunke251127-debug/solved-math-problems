import RoutePeak
import Mathlib.Data.Fintype.Option

/-! The unweighted comparison in the discussion of reachability.
Only an arc's own endpoints are tested, including parallel or loop labels. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type} {V : Finset ι} {E : Finset σ} {f g : σ → ι}

theorem Needed.bound [DecidableEq σ] (h : Needed E f g) (a : InRange E V f g) :
    E.card ≤ max (2*(V.card-1)) (V.card^2/4) := by
  classical
  rcases V.eq_empty_or_nonempty with em|v
  · have no : E = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun e i => notMem_empty _ (em ▸ (a e i).1)
    simp [no]
  obtain ⟨r,p⟩ := roots_exist E V f g
  have q := p.arcs a h
  have lo := card_pos.mpr (v.image r)
  have hi := card_image_le (f := r) (s := V)
  by_cases c : (V.image r).card ≤ 7
  · have u : (V.image r).card^2 + 7 ≤ 8*(V.image r).card := by nlinarith
    omega
  have u : 8*V.card + (V.image r).card^2 ≤ V.card^2 + 8*(V.image r).card := by
    nlinarith
  omega

/-- A bipartite orientation with all arcs going in one direction. -/
theorem directed_grid (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    Needed (univ : Finset (α × β))
      (fun p => Sum.inl p.1 : α × β → α ⊕ β)
      (fun p => Sum.inr p.2) := by
  rintro ⟨x,y⟩ _ route
  let S : α ⊕ β → Prop := Sum.elim (· = x) (· ≠ y)
  have cl : ∀ e ∈ (univ : Finset (α × β)).erase (x,y), S (.inl e.1) → S (.inr e.2) := by
    rintro ⟨a,b⟩ i t eq
    exact (mem_erase.mp i).1 (Prod.ext t eq)
  exact route S cl rfl rfl

/-- Centre none and one leaf per i. Two labelled arcs per leaf. -/
def spike {α : Type} (e : α × Bool) : Option α :=
  if e.2 then some e.1 else none

def backSpike {α : Type} (e : α × Bool) : Option α :=
  if e.2 then none else some e.1

theorem double_star (α : Type) [Fintype α] [DecidableEq α] :
    Needed (univ : Finset (α × Bool)) spike backSpike := by
  rintro ⟨x,t⟩ _ route
  cases t
  · let S : Option α → Prop := (· ≠ some x)
    apply route S _ (by simp [S,spike]) (by rfl)
    rintro ⟨a,t⟩ i
    have u := (mem_erase.mp i).1
    cases t <;> simp_all [S,spike,backSpike]
  · let S : Option α → Prop := (· = some x)
    have eq : (none : Option α) = some x := by
      refine route S ?_ rfl
      rintro ⟨a,t⟩ i
      have u := (mem_erase.mp i).1
      cases t <;> simp_all [S,spike,backSpike]
    contradiction

def ArcSize (n m : ℕ) : Prop :=
  ∃ (ι σ : Type) (_ : Fintype ι) (_ : Fintype σ) (_ : DecidableEq σ)
    (f g : σ → ι), Fintype.card ι = n ∧ Fintype.card σ = m ∧ Needed univ f g

theorem arc_maximum (n : ℕ) : ArcSize n (max (2*(n-1)) (n^2/4)) := by
  rcases le_total (2*(n-1)) (n^2/4) with h|h
  · rw [max_eq_right h]
    let a := n/2
    let b := n-a
    have ab : a+b=n := by unfold b a; omega
    have prod := balanced a b n ab (by unfold b a; omega) (by unfold b a; omega)
    refine ⟨Fin a ⊕ Fin b, Fin a × Fin b, inferInstance, inferInstance, inferInstance,
      _,_,?_,?_,directed_grid _ _⟩
    · simpa using ab
    · simpa using prod
  rw [max_eq_left h]
  by_cases hz : n=0
  · subst n
    refine ⟨Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, id,id,
      by simp,by simp,?_⟩
    intro e _
    exact Fin.elim0 e
  refine ⟨Option (Fin (n-1)), Fin (n-1) × Bool, inferInstance, inferInstance, inferInstance,
    spike,backSpike,?_,?_,double_star _⟩
  · simp; omega
  simp [Nat.mul_comm]

end Screening.Layers
