import CellAttain

/-! The fixed-end maximum on networks admitting a selected support
with the local degree condition. No condition is imposed on routes
not used by the selection. There is no bound on the ambient type. -/
namespace Screening.Cells
open Finset Layers Layers.Seat
set_option synthInstance.maxSize 2048

def Models {σ : Type} [Fintype σ] [DecidableEq σ] (a b K m : ℕ)
    (D : Layers.Net σ) (f g : σ → σ) : Prop :=
  (layer D left).card = a ∧ (layer D right).card = b ∧
  (centers D K).card = m ∧ Chosen D (centers D K) K f g ∧
  rowCondition (layer D left) (support (centers D K) f g)

def Realized (a b K m : ℕ) : Prop :=
  ∃ (σ : Type) (F : Fintype σ) (E : DecidableEq σ) (D : Layers.Net σ)
      (f g : σ → σ), @Models σ F E a b K m D f g

theorem fixed_end_exact (a b K : ℕ) :
    Realized a b K (grid a b K) ∧ ∀ m, Realized a b K m → m ≤ grid a b K := by
  constructor
  · obtain ⟨l,r⟩ := stair_sizes a b K
    exact ⟨Stairs a b K,inferInstance,inferInstance,stairs a b K,lead,finishAt,
      l,r,stair_count a b K,stair_selection a b K,stair_condition a b K⟩
  · rintro m ⟨σ,F,E,D,f,g,l,r,h,v,t⟩
    rw [← h,← l,← r]
    exact middle_upper v t

end Screening.Cells
