import TrineRows
import TrineSteps
import TrineRules

/-! All finite tables are closed kernel proofs. -/
namespace Hex.Honey
open Grow

theorem trine_tables : World.TrineTables :=
  ⟨germSteps,trineGrid4,trineGrid5,trineGrid7⟩

end Hex.Honey
