import AsterResult
import AsterRoll
import AsterTriple

/-! The four-way hub supplies 532 orbits, all with trivial stabilizer. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem twenty_one : CountsClasses (OfTree 21) 532 := Short21.count

theorem plain21 (h : OfTree 21 A) : Asymmetric A :=
  plain_remainder.2 A (belongs (i:=14) h)

theorem direct21 : DirectCount (OfTree 21) 1064 :=
  twenty_one.doubled stable_tree (fun _ h => (plain21 h).no_flip)

theorem ninth_row : CountsClasses (Part {14}) 532 := single (i:=14) twenty_one

theorem enriched (a : CountsClasses EightTrees 252025) :
    252580≤Grow.N 10 ∧ CountsClasses (Tail {14}) (Grow.N 10-252557) := by
  obtain ⟨h,t⟩ := split a ninth_row
  rw [card_singleton] at h
  exact ⟨by omega,t⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
