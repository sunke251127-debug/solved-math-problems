import ArcBlock

/-! An exact criterion before any lower bound on the number of vertices.
The blocker is vertex-only. It suffices to fail the blocker and all other
copies. This last implication uses the mixed-fault convention. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
  {E H J : Finset σ} {X Y : Finset ι} {f g : σ → ι} {e d : σ} {r : ℕ}

def IndexedCost (H : Finset σ) (f g : σ → ι) (r : ℕ) : Prop :=
  ∀ e ∈ H, ∃ Y, blockOther H f g e Y ∧ (copies H f g e).card + Y.card ≤ r+1

theorem blocker_local (i : e ∈ H) (k : blockOther H f g e X)
    (q : (copies H f g e).card + X.card ≤ r+1) : LocalNeed H f g r e := by
  have v := card_erase_add_one (copy_mem (f := f) (g := g) i)
  refine ⟨X,(copies H f g e).erase e,by omega,?_,?_⟩
  · exact mem_filter.mpr ⟨i,k.1,k.2.1,notMem_erase _ _⟩
  intro w
  apply k.2.2
  apply w.mono
  intro d h
  obtain ⟨m,a,b,c⟩ := mem_filter.mp h
  obtain ⟨ne,u⟩ := mem_erase.mp m
  exact mem_filter.mpr ⟨u,a,b,fun x => c (mem_erase.mpr ⟨ne,x⟩)⟩

theorem minimal_iff_cost (a : H ⊆ E) (p : Keeps E H f g r) :
    MinimalKeep E H f g r ↔ IndexedCost H f g r := by
  constructor
  · exact fun u _ i => (u.local_need i).blocker
  intro z
  apply local_minimal a p
  intro d hd
  obtain ⟨_,m,v⟩ := z d hd
  exact blocker_local hd m v

theorem preserver_cost :
    MinimalKeep E E f g r ↔ IndexedCost E f g r :=
  minimal_iff_cost (Subset.refl _) (fun _ _ _ _ _ _ _ w => w)

theorem MinimalKeep.copy_bound (a : MinimalKeep E H f g r) (i : e ∈ H) :
    (copies H f g e).card ≤ r+1 := by
  obtain ⟨_,_,u⟩ := (a.local_need i).blocker
  exact le_trans (Nat.le_add_right _ _) u

end Screening.Layers
