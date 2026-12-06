import EditCode.FiveGraph

namespace EditCode.Double13

/-- Every legal k-word tail code has a catalogue entry with exactly its bits. -/
def Covers (k : Nat) (entries : Array Nat) : Prop :=
  ∀ c : List Five.Vertex,
    c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) → c.length = k →
    ∃ i : Fin entries.size, ∀ w : Five.Vertex, (entries[i.val]).testBit w.val = true ↔ w ∈ c

abbrev Envelope := Covers 13

end EditCode.Double13
