import Patterns.AxisFlowRowGridCheck

/-!
# From unordered checks to ordered corner pairs

The mixed terms are symmetric in the two corners. Only
one triangle of each matrix needs to be checked.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

def checks (p h s : ℕ) : List Corner → Bool
  | [] => true
  | u::us => ((u::us).all fun v => verify p h s u v) && checks p h s us

def Valid (p h s : ℕ) (us : List Corner) : Prop :=
  ∀ u ∈ us, ∀ v ∈ us, Pass p h s u v

theorem Pass.symm (ht : Pass p h s u v) : Pass p h s v u := by
  constructor
  · intro i
    rw [show turn h h v u p i=turn h h u v p i by unfold turn; ring]
    exact ht.1 i
  intro i j hij
  rw [curve_symm]
  exact ht.2 i j hij

theorem checks_valid (hh : 2 ≤ h) (ok : checks p h s us=true) : Valid p h s us := by
  induction us with
  | nil => simp [Valid]
  | cons u us ih =>
    rw [checks,Bool.and_eq_true,List.all_eq_true] at ok
    have he (v : Corner) (hv : v ∈ u::us) := verify_ok hh (ok.1 v hv)
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl|ha'
    · exact he b hb
    rcases List.mem_cons.mp hb with rfl|hb'
    · exact (he a (List.mem_cons_of_mem _ ha')).symm
    exact ih ok.2 a ha' b hb'

end RowGrid

end Patterns.Weighted.AxisFlow
