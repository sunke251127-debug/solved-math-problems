import Row12Replay.FinalProof

namespace EditCode

/-- The selected finite prefix and matrix replays establish the exact optimum. -/
theorem maximum_thirty_five :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) :=
  Row12Replay.finalProof

#print axioms maximum_thirty_five

end EditCode