import Patterns

/-! Independent kernel reductions for the shift formula and the exact right
endpoints. The smaller row below uses different parameters from LongJumps. -/

namespace Patterns.Weighted.LongRow
open FiniteRow

example : value 420 85 4 1 1 0 12 = 11421110817569805721505886518951434733916 := by
  decide +kernel
example : value 420 85 4 1 0 0 14 = 36198065499718186379180902951500188016781782 := by
  decide +kernel
example : value 420 85 4 0 0 0 14 = 36193793593860797971158275386852368224550370 := by
  decide +kernel
example : value 420 85 4 0 0 1 11 = 42952556279314328495542218630034820900 := by
  decide +kernel

example (w : Family) (hp : w.a+w.b=85) (hb : w.base=true) :
    0 < w.words 420 209 ∧ ¬ 0 < w.words 420 210 := by
  rw [(words_support w (by omega) 420 209 (by decide)).2,
      (words_support w (by omega) 420 210 (by decide)).2, hb]
  decide

example (w : Family) (hp : w.a+w.b=85) (hb : w.base=false) :
    0 < w.words 420 210 ∧ ¬ 0 < w.words 420 211 := by
  rw [(words_support w (by omega) 420 210 (by decide)).2,
      (words_support w (by omega) 420 211 (by decide)).2, hb]
  decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem row223 : wins (value 223 50 4 1 1 0) 9 7 105=true := by
  decide +kernel

example (w : Family) (hp : w.a+w.b=50) (hb : w.base=true) (hs : w.start=false)
    (hz : w.z=1) : Down.Winner w 223 7 9 := by
  exact unit_winner w 223 50 4 1 1 0 9 7 105 (by decide) hp (by decide) (by decide)
    (by simp [Family.offset,hb,hs]) (by simp [Family.model,hb,hs])
    (by simp [Family.model,hb,hs]) hz (by decide) (by decide) (by rw [hb]; decide) row223

end Patterns.Weighted.LongRow
