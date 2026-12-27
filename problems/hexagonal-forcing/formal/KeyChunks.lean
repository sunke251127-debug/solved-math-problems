import AngularList

/-! Split a long list into bounded kernel computations. -/
namespace Hex.Honey.Grow
variable {L : Stock} {i j : ℕ} {v w : List ℤ}

def KeyChunks (L : Stock) (i : ℕ) (v : List ℤ) :=
  L.map localKey=v ++ (L.drop i).map localKey

theorem KeyChunks.first (e : ((L.drop 0).take i).map localKey=v) : KeyChunks L i v := by
  unfold KeyChunks
  rw [← e,List.drop_zero,← List.map_append,List.take_append_drop]

theorem KeyChunks.next (a : KeyChunks L i v) (e : ((L.drop i).take j).map localKey=w) :
    KeyChunks L (i+j) (v++w) := by
  unfold KeyChunks at *
  rw [a,← e,List.append_assoc,← List.drop_drop,← List.map_append,List.take_append_drop]

theorem KeyChunks.done (a : KeyChunks L i v) (h : L.length=i) : L.map localKey=v := by
  simpa only [KeyChunks,List.drop_eq_nil_of_le h.le,List.map_nil,List.append_nil] using a

theorem different_keys (v : List ℤ)
    (h : (v.mergeSort (fun a b => decide (a≤b))).IsChain (· < ·)) : v.Nodup :=
  (List.mergeSort_perm v _).nodup_iff.mp
    ((List.isChain_iff_pairwise.mp h).imp (fun e => ne_of_lt e))

end Hex.Honey.Grow
