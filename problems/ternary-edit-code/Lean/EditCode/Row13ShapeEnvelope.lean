import EditCode.Double13Enumerate
import EditCode.PrefixProfiles
import EditCode.Double13FilterBase

namespace EditCode.Double13

def shapeEntries (a b d : Nat) := generate [plan a b d]

theorem cover_by_shape {c : List Word} (hc : ValidCode c) {a b d : Nat}
    (ha : (PackedSections.slice c (some 0)).length = a)
    (hb : (PackedSections.slice c (some 1)).length = b)
    (hd : (PackedSections.slice c (some 2)).length = d) :
    ∃ i : Fin (shapeEntries a b d).size,
      ∀ w : Five.Vertex, (shapeEntries a b d)[i.val].testBit w.val = true ↔ w ∈ rowProjection c 0 :=
  cover_one_plan _ (rowProjection_valid hc 0)
    ((PackedSections.row_subcount c 0).trans ha)
    ((PackedSections.row_subcount c 1).trans hb)
    ((PackedSections.row_subcount c 2).trans hd)


theorem zero_word_mem {c : List Word} {v : Five.Vertex} (h : v ∈ rowProjection c 0) : word 0 v ∈ c := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨mem,hr⟩ := List.mem_filter.mp hw
  rwa [word_of_tail (beq_iff_eq.mp hr)]

theorem represented_by_shape {c : List Word} (hc : ValidCode c) {a b d : Nat}
    (ha : (PackedSections.slice c (some 0)).length = a)
    (hb : (PackedSections.slice c (some 1)).length = b)
    (hd : (PackedSections.slice c (some 2)).length = d) :
    ∃ i : Fin (shapeEntries a b d).size,
      ∀ w : Five.Vertex, (shapeEntries a b d)[i.val].testBit w.val = true → word 0 w ∈ c := by
  obtain ⟨i,hi⟩ := cover_by_shape hc ha hb hd
  exact ⟨i,fun w hit => zero_word_mem ((hi w).mp hit)⟩

end EditCode.Double13
