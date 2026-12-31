import TrineList

/-! The finite prefix plus one full period. An extra pair appears exactly when both a half-turn and an exchanging reflection are possible at a double junction. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

def tally (k : ℕ) :=
  (menu k).card + modeCount k - 1 +
    (if 14≤k ∧ (k%8=2 ∨ k%8=6) then 2 else 0)

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000

theorem table_check : ∀ k ∈ Icc 1 62, (pairsAt k).card=tally k := by
  decide +kernel

theorem table_peaks : ∀ k ∈ Icc 1 62, tally k≤17 ∧ (tally k=17 ↔ k%24=6 ∧ 30≤k) := by
  decide +kernel

end Ternary

end Hex.Honey
