import BookParts

/-! Disjoint unions over arbitrary finite sets of forcing numbers. Classification is by congruence in the plane, without an order label. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Atlas
open Saddle

def AtOrders (S : Finset ℕ) (A : Finset Pt) :=
  ∃ k ∈ S, Optimal A k

theorem counted (S : Finset ℕ) :
    CountsClasses (AtOrders S) (∑ k ∈ S, N k) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun A => ?_⟩
    constructor
    · rintro ⟨k,h,_⟩
      exact False.elim (notMem_empty k h)
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  | @insert k S h ih =>
    rw [sum_insert h]
    have v : CountsClasses (fun A => Optimal A k) (N k) := N_complete k
    have z : ∀ A, Optimal A k → AtOrders S A → False := by
      rintro A a ⟨i,b,u⟩
      have e : k=i := a.2.2.1.symm.trans u.2.2.1
      exact h (e.symm ▸ b)
    apply (Saddle.unite v ih z).rewrite
    intro A
    constructor
    · rintro (a|⟨i,b,u⟩)
      · exact ⟨k,mem_insert_self _ _,a⟩
      exact ⟨i,mem_insert_of_mem b,u⟩
    rintro ⟨i,x,a⟩
    rcases mem_insert.mp x with rfl | b
    · exact .inl a
    exact .inr ⟨i,b,a⟩

def FirstOrders (k : ℕ) (A : Finset Pt) :=
  ∃ i, 1≤i ∧ i≤k ∧ Optimal A i

theorem through (k : ℕ) :
    CountsClasses (FirstOrders k) (∑ j ∈ range k, N (j+1)) := by
  let f := fun j : ℕ => j+1
  have inj : Function.Injective f := fun i j h => Nat.succ.inj h
  have t := counted ((range k).image f)
  rw [sum_image inj.injOn] at t
  apply t.rewrite
  intro A
  constructor
  · rintro ⟨i,a,b⟩
    obtain ⟨j,m,rfl⟩ := mem_image.mp a
    have := mem_range.mp m
    exact ⟨j+1,by omega,by omega,b⟩
  rintro ⟨i,a,b,c⟩
  exact ⟨i,mem_image.mpr ⟨i-1,mem_range.mpr (by omega),Nat.sub_add_cancel a⟩,c⟩

end Grow.Atlas
end Hex.Honey
