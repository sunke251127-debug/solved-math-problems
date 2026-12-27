import GridRun4
import GridRun5
import GridRun7
import GridRun8
import GridRun10
import ColdProof4
import ColdProof5
import ColdProof7
import ColdProof8
import ColdProof10
import HighProof10
import HighProof12
import Table10
import Table11
import Table12
import Table13
import TenCoverage
import Growth10
import LocalBooks

/-! Discharge both geometric chart hypotheses. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem defect_tables : World.DefectTables :=
  World.defect_book loose2 loose3 loose6 gridRun4 gridRun5 gridRun7 cold4n0 cold5n0 cold7n0

theorem Grow.level13 : Level 13 pool13 := by
  have v : Level 11 pool11 := advance level10 (by decide) table10
  have w : Level 12 pool12 := advance v (by decide) table11
  exact advance w (by decide) table12

theorem heavy_tables : World.HeavyTables :=
  World.heavy_book level7 level10 level13 gridRun8 gridRun10 seen10 table13
    cold8n2 cold8n3 cold10n4 high10 high12

end Hex.Honey
