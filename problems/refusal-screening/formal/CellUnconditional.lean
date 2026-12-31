import CellMaximum
import CellDense

/-! For large budgets the fixed-end answer is exact for every network.
No constraint on repeated degrees or on the minimum cut size. -/
namespace Screening.Cells
open Finset Layers Layers.Seat
set_option synthInstance.maxSize 2048

theorem dense_middle {σ : Type} [DecidableEq σ] [Fintype σ]
    (D : Layers.Net σ) (K : ℕ)
    (big : 2*((layer D left).card+(layer D right).card) ≤ K+4) :
    (centers D K).card ≤ grid (layer D left).card (layer D right).card K := by
  obtain ⟨f,g,h⟩ := select_centers D K
  have first : ∀ y ∈ centers D K, f y ∈ layer D left :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,(D.valid (h _ m).1).1⟩
  rw [total_groups first g]
  refine dense_budget (selection_budget h _) ?_ big
  intro i _ j hj
  obtain ⟨y,m,_,rfl⟩ := support_iff.mp hj
  exact mem_filter.mpr ⟨mem_univ _,(D.valid (h y m).1).2.2⟩

def AnyRealized (a b K m : ℕ) : Prop :=
  ∃ (σ : Type) (_F : Fintype σ) (_E : DecidableEq σ) (D : Layers.Net σ),
    (layer D left).card = a ∧ (layer D right).card = b ∧ (centers D K).card = m

theorem fixed_end_lower (a b K : ℕ) :
    AnyRealized a b K (grid a b K) := by
  obtain ⟨l,r⟩ := stair_sizes a b K
  exact ⟨Stairs a b K,inferInstance,inferInstance,stairs a b K,l,r,stair_count a b K⟩

theorem dense_fixed_end_exact (a b K : ℕ) (big : 2*(a+b) ≤ K+4) :
    AnyRealized a b K (grid a b K) ∧
      ∀ m, AnyRealized a b K m → m ≤ grid a b K := by
  refine ⟨fixed_end_lower a b K,?_⟩
  rintro m ⟨σ,F,E,D,l,r,h⟩
  rw [← h,← l,← r]
  exact dense_middle D K (by rw [l,r]; exact big)

end Screening.Cells
