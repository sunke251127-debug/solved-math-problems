import CanopySpan
import SurfRays
import EstuaryFailure

/-! Exact criterion for the complete directed histogram, and for the existence of any finite distinguishing list. All failures are witnessed by optimal hexagonal systems. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


theorem negative (g : ¬Admissible k) : Confusion k := by
  obtain ⟨n,h⟩ := complement g
  rcases h with rfl|rfl|rfl|rfl
  · exact recurring n
  · exact Harbors.family17 n
  · exact Harbors.family24 n
  exact Harbors.family27 n

theorem confusion_iff (h : 3≤k) : Confusion k ↔ ¬Admissible k :=
  ⟨fun c s => no_confusion h (positive h s).2 c,negative⟩

theorem spectrum (h : 3≤k) : Reconstructs k ↔ Admissible k := by
  refine ⟨fun s => ?_,fun v => (positive h v).2⟩
  exact of_not_not fun g => no_confusion h s (negative g)

theorem finite_iff (h : 3≤k) : (∃ l, Sufficient k l) ↔ Admissible k := by
  refine ⟨?_,fun v => ⟨_,(positive h v).1⟩⟩
  rintro ⟨l,b⟩
  exact of_not_not fun g => no_finite h (negative g) l b

theorem witnesses (h : 3≤k) :
    (∃ D E : World, Optimal D.A k ∧ Optimal E.A k ∧
      (∀ m, (Shores.read D.A m).card=(Shores.read E.A m).card) ∧ ¬CommonTree D E) ↔
      k=14 ∨ k=17 ∨ k=18 ∨ k=21 ∨ k=22 ∨ 24≤k := by
  change Confusion k ↔ _
  rw [confusion_iff h]
  unfold Admissible
  omega

theorem final_threshold : IsLeast {j : ℕ | ∀ k ≥ j, Confusion k} 24 := by
  refine ⟨fun k l => negative (by unfold Admissible;omega),?_⟩
  intro j a
  by_contra! b
  exact no_confusion (by decide : 3≤23) K23.known.2 (a 23 (by omega))

end Canopy

end Hex.Honey.Books
