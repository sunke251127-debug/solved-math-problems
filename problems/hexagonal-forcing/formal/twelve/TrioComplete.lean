import TrioFacts
import TriResult15
import TriResult17
import TriResult23

/-! Exact equality cases, classified without any input matching or external count. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Trio

theorem row_fifteen : CountsClasses (OfTree 15) 7562 := TriResult15.classes.2
theorem row_seventeen : CountsClasses (OfTree 17) 6802 := TriResult17.classes.2
theorem row_twenty_three : CountsClasses (OfTree 23) 17431 := TriResult23.classes.2

theorem census : CountsClasses (Part threeRows) 32327 :=
  sum_three row_fifteen row_seventeen row_twenty_three

theorem equality_cases : CountsClasses Many 32327 ∧ DirectCount Many 64654 := by_sides census

theorem split_by_sizes :
    CountsClasses (Bin 0 0) 7562 ∧ CountsClasses (Bin 1 0) 6802 ∧
    CountsClasses (Bin 0 1) 532 ∧ CountsClasses (Bin 1 1) 17431 := by
  have e (b d : ℕ) (i : b ∈ [0,1]) (j : d ∈ [0,1]) :
      ∀ A, OfTree (Books.Trio.label b d) A ↔ Bin b d A :=
    fun _ => (bin_iff i j).symm
  exact ⟨row_fifteen.rewrite (e 0 0 (by decide) (by decide)),
    row_seventeen.rewrite (e 1 0 (by decide) (by decide)),
    twenty_one.rewrite (e 0 1 (by decide) (by decide)),
    row_twenty_three.rewrite (e 1 1 (by decide) (by decide))⟩

theorem count_equality (n : ℕ) : CountsClasses Many n ↔ n=32327 :=
  ⟨fun h => h.unique equality_cases.1,fun h => h.symm ▸ equality_cases.1⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
