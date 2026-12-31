import OrchardCatalog
import OrchardEdge
import SkeletonAtlas

/-! Exact complexity for each possible collection of orders. The locality constants are attained, and eight queries are necessary precisely in the presence of both ten and thirteen. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Orchard
open Sections Estuary Estuary.Lagoon Canopy Skeleton
variable {S T : Set ℕ} {l w domain : List ℕ} {book : ℕ → List Capsule}
  {s : Finset ℕ} {b : Bool} {n m : ℕ} {X Y : Tests}

theorem admitted_of (h : ∀ k ∈ S, 3≤k) (v : Budget b S n) : Admitted S := by
  obtain ⟨s,e,_⟩ := v
  intro k y
  refine ⟨h k y,?_⟩
  by_contra d
  have g := Canopy.negative d
  cases b
  · exact exclude e y (h k y) g
  change Labelled S s at e
  obtain ⟨D,E,p,q,u,t⟩ := g
  apply t (e k y p q _)
  intro m _
  have w := u m
  rwa [Shores.exact_count (h k y) p,Shores.exact_count (h k y) q] at w

theorem decide_orders (h : ∀ k ∈ S, 3≤k) :
    Budget b S n ↔ Admitted S ∧ Avoid S (obstructions b n) := by
  refine ⟨fun v => ?_,fun t => (answer Canopy.Recovery.tables t.1).mpr t.2⟩
  have w := admitted_of h v
  exact ⟨w,(answer Canopy.Recovery.tables w).mp v⟩

theorem local_budget (h : ∀ k ∈ S, 3≤k) :
    Budget b S n ↔ ∀ l : List ℕ, l.length ≤ depth b → Members l ⊆ S →
      Budget b (Members l) n := by
  refine ⟨fun p _ _ e => restrict e p,?_⟩
  intro f
  have g : Admitted S := by
    intro k w
    have v : Members [k] ⊆ S := by
      intro i t
      have u : i=k := by simpa [Members] using t
      exact u.symm ▸ w
    have p := f [k] (by cases b <;> simp [depth]) v
    exact admitted_of (fun i j => h i (v j)) p (show k ∈ Members [k] by simp [Members])
  exact (short_test Canopy.Recovery.tables g).mpr f

theorem sharp_constants :
    Example true (Members [10,13]) 7 ∧ Example false (Members [3,7,8,12,15,20]) 4 :=
  ⟨pair Canopy.Recovery.tables,six Canopy.Recovery.tables⟩

theorem eighth (h : ∀ k ∈ S, 3≤k) :
    IsLeast {i | Budget b S i} 8 ↔ Admitted S ∧ 10 ∈ S ∧ 13 ∈ S := by
  refine ⟨fun z => ?_,fun z => (top Canopy.Recovery.tables z.1).mpr z.2⟩
  have w := admitted_of h (show Budget b S 8 from z.1)
  exact ⟨w,(top Canopy.Recovery.tables w).mp z⟩

end Orchard

end Hex.Honey.Books
