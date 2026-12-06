import EditCode.Double13Bounds
import Double13Replay.Pair
import Row12Replay.Complete
import MatrixReplay.Resolved

namespace EditCode.Double13.Native

theorem maximum_thirty_five :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) :=
  GPU.exact_of_resolved (no_thirteen excluded Row12Replay.mixed)
    (fun _ hc hn => PackedSections.Native.no_fourteen hc hn) MatrixReplay.resolved

#print axioms maximum_thirty_five

end EditCode.Double13.Native
