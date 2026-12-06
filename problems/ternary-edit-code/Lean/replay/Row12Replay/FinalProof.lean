import EditCode.GlobalExactPair

namespace Row12Replay
open EditCode

theorem finalProof :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) :=
  Double13.Native.maximum_thirty_five

end Row12Replay
