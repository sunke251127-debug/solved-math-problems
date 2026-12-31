import CellProject

/-! A degree criterion on a selected support in an arbitrary
three-layer network. One route per pivotal middle vertex suffices. -/
namespace Screening.Cells
open Finset Layers Layers.Seat

variable {σ : Type} [DecidableEq σ] [Fintype σ] {D : Layers.Net σ}
    {K : ℕ} {f g : σ → σ}

noncomputable def centers (D : Layers.Net σ) (K : ℕ) : Finset σ :=
  (votes D K).filter fun y => D.col y = middle

def layer (D : Layers.Net σ) (s : Seat) : Finset σ :=
  univ.filter fun y => D.col y = s

theorem mem_centers {y : σ} : y ∈ centers D K ↔ Pivotal D K y ∧ D.col y = middle := by
  rw [centers,mem_filter,mem_votes]

theorem select_centers (D : Layers.Net σ) (K : ℕ) :
    ∃ f g, Chosen D (centers D K) K f g :=
  choose_routes fun _ h => (mem_centers.mp h).symm

theorem middle_upper (h : Chosen D (centers D K) K f g)
    (s : rowCondition (layer D left) (support (centers D K) f g)) :
    (centers D K).card ≤ grid (layer D left).card (layer D right).card K := by
  refine chosen_bound h _ _ ?_ ?_ s
  · intro y m
    exact mem_filter.mpr ⟨mem_univ _,(D.valid (h y m).1).1⟩
  · intro y m
    exact mem_filter.mpr ⟨mem_univ _,(D.valid (h y m).1).2.2⟩

theorem middle_degree (h : Chosen D (centers D K) K f g)
    (few : ∀ a b : ℕ, a ≤ b →
       ((layer D left).filter fun i => a ≤ (support (centers D K) f g i).card ∧
          (support (centers D K) f g i).card ≤ b).card ≤ b+1-a+1) :
    (centers D K).card ≤ grid (layer D left).card (layer D right).card K :=
  middle_upper h (condition_of_degrees few)

end Screening.Cells
