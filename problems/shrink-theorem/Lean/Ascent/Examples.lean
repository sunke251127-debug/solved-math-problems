import Ascent.Automaton

namespace Ascent

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem first_counts : (List.range 7).map A = [1,1,2,5,13,34,90] := by
  rw [show A = (fun n => continuations n (encode [])) from funext exact_count]
  decide

end Ascent
