import SixteenWitnesses
import PairRepresentatives

/-! The fifteen incidence-tree and stabilizer combinations all occur. Distinct representatives are incongruent. No count of all individual shapes at order sixteen is asserted. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open PointGroup
namespace Census16
variable {r : ℕ} {b s e : Bool} {u : PointGroup.Label}

open World Grow.Types16

theorem example_check : List.Forall₂ Shown listedPairs representatives := witnesses

theorem all_fifteen :
    representatives.length=15 ∧
    representatives.Pairwise (fun L M => ¬Congruent L.toFinset M.toFinset) ∧
    ∀ L ∈ representatives, Optimal L.toFinset 16 := by
  refine ⟨rfl,separated_lists example_check fifteen.1,?_⟩
  intro L v
  obtain ⟨_,_,h⟩ := lookup_right example_check v
  exact h.1.1

theorem tree_and_symmetry (t : Branch16) (v : Label) :
    (∃ A, Presented A t ∧ HasLabel A v) ↔
    v=plain ∨ (t=.evenSix ∨ t=.starSix) ∧ (v=rotation ∨ v=reflection) :=
  exact_menu example_check t v

theorem rows_realized (v : RootData) : (∃ A, HasRow16 A v) ↔ v ∈ rows16 :=
  exact_rows example_check v

theorem types_realized (t : Branch16) : ∃ A, Presented A t ∧ Asymmetric A := by
  obtain ⟨A,h,w⟩ := (tree_and_symmetry t plain).mpr (.inl rfl)
  have n : 0<A.card := by rw [h.1.2.2.2,formula];decide
  exact ⟨A,h,(asymmetric_iff n).mp w.1.1⟩

theorem tree_classification :
    Optimal A 16 ↔ ∃! x : Pair, x ∈ listedPairs ∧ Presented A x.1 ∧ HasLabel A x.2 := by
  simp only [presented_iff]
  exact partition

end Census16

end Hex.Honey
