import Patterns.AxisFlowLagCheck

/-!
# Symmetric pairs of integer rows

One triangle of the finite list suffices for both
inequalities. The strip parameter is unbounded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

def verify (h s : ℕ) (u v : Corner) :=
  strips h (2*(h+h-1)) (turn h h u v) && strips h (4*h-1) (delta h s u v)

def checks (h s : ℕ) : List Corner → Bool
  | [] => true
  | u::us => ((u::us).all fun v => verify h s u v) && checks h s us

def Pass (h s : ℕ) (u v : Corner) : Prop :=
  ∀ p t, 5 ≤ p → 1 ≤ t → 0 ≤ turn h h u v p t ∧ 0 ≤ delta h s u v p t

def Valid (h s : ℕ) (us : List Corner) : Prop :=
  ∀ u ∈ us, ∀ v ∈ us, Pass h s u v

theorem Pass.symm (ht : Pass h s u v) : Pass h s v u := by
  intro p t hp hl
  rw [show turn h h v u p t=turn h h u v p t by unfold turn; ring,
    show delta h s v u p t=delta h s u v p t by unfold delta; ring]
  exact ht _ _ hp hl

theorem verify_ok (hh : 2 ≤ h) (ht : verify h s u v=true) : Pass h s u v := by
  rw [verify,Bool.and_eq_true] at ht
  exact fun _ _ hp hl => ⟨strips_ok (turn_degree hh _ _ _) ht.1 hp hl,
    strips_ok (delta_degree hh _ _ _) ht.2 hp hl⟩

theorem checks_valid (hh : 2 ≤ h) (ok : checks h s us=true) : Valid h s us := by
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

end LagGrid

end Patterns.Weighted.AxisFlow
