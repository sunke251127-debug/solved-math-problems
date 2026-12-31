import Seed12
import AsterKeys

/-! Complete catalogue, up to all lattice isometries, for the order-ten four-way hub. -/

namespace Hex.Honey.Grow.Short21
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem roster : (Aster.population desk).length=532 ∧
    Represents Aster.Kind
      (fun i : Fin (Aster.population desk).length => ((Aster.population desk).get i).toFinset) :=
  Aster.catalogue Seed12.initial legal stock all_pairs exact_keys distinct (by decide +kernel)

theorem count : CountsClasses Aster.Kind 532 := by
  have g (n : ℕ) (h : (Aster.population desk).length=n) : CountsClasses Aster.Kind n := by
    subst n
    exact ⟨_,roster.2⟩
  exact g 532 roster.1

theorem count_iff (n : ℕ) : CountsClasses Aster.Kind n ↔ n=532 :=
  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩

end Hex.Honey.Grow.Short21
