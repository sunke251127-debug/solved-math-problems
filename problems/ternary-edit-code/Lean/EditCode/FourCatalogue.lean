import EditCode.Four

namespace EditCode.FourCatalogue
open Four (Vertex)

private abbrev Compatible (a b : Vertex) := 3 ≤ editDistance (Four.digits a) (Four.digits b)

private theorem symm {a b : Vertex} (h : Compatible a b) : Compatible b a := by
  simpa only [Compatible, editDistance_comm (Four.digits b) (Four.digits a)] using h

private theorem irrefl (a : Vertex) : ¬ Compatible a a := by simp [Compatible]

/-- Taking the pivot before skipping it enumerates increasing vertex lists
in lexicographic order when the initial pool is the standard finite range. -/
private def enumerate : Nat → Nat → List Vertex → List (List Vertex)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | _+1, _+1, [] => []
  | n+1, k+1, x::xs =>
    if xs.length < k then [] else
      ((enumerate n k (xs.filter (Four.edge x))).map (x :: ·)) ++
        enumerate n (k+1) xs

def vertices (k : Nat) : Array (List Vertex) :=
  (enumerate 81 k (List.finRange 81)).toArray

private theorem enumerate_complete {fuel k : Nat} {pool c : List Vertex}
    (hf : pool.length ≤ fuel) (hc : c.Pairwise Compatible) (hlen : c.length = k)
    (hin : ∀ v ∈ c, v ∈ pool) :
    ∃ w ∈ enumerate fuel k pool, c.Perm w := by
  induction fuel generalizing k pool c with
  | zero =>
    cases k with
    | zero =>
      have : c = [] := List.length_eq_zero_iff.mp hlen
      subst c
      exact ⟨[], by simp [enumerate], .nil⟩
    | succ k =>
      have := Search.length_le_pool (R := Compatible) symm irrefl hc hin
      omega
  | succ n ih =>
    cases k with
    | zero =>
      have : c = [] := List.length_eq_zero_iff.mp hlen
      subst c
      exact ⟨[], by simp [enumerate], .nil⟩
    | succ k =>
      have hcap := Search.length_le_pool (R := Compatible) symm irrefl hc hin
      cases pool with
      | nil => simp only [List.length_nil] at hcap; omega
      | cons x xs =>
        simp only [List.length_cons] at hf hcap
        have hshort : ¬ xs.length < k := by omega
        have htail : xs.length ≤ n := by omega
        simp only [enumerate, if_neg hshort]
        by_cases hx : x ∈ c
        · have hp := List.perm_cons_erase hx
          have hpw := List.pairwise_cons.mp (hc.perm hp symm)
          have ht : (c.erase x).length = k := by
            rw [List.length_erase_of_mem hx, hlen]
            omega
          have hsub : ∀ y ∈ c.erase x, y ∈ xs.filter (Four.edge x) := by
            intro y hy
            have rel := hpw.1 y hy
            have ne : y ≠ x := fun eq => irrefl x (eq ▸ rel)
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hin y (List.erase_subset hy))).resolve_left ne,
              (Four.edge_spec x y).trans (decide_eq_true rel)⟩
          obtain ⟨w, hw, perm⟩ := ih (Nat.le_trans (List.length_filter_le ..) htail) hpw.2 ht hsub
          exact ⟨x::w, List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩),
            hp.trans (perm.cons x)⟩
        · have hsub : ∀ y ∈ c, y ∈ xs := fun y hy =>
            (List.mem_cons.mp (hin y hy)).resolve_left (fun e => hx (e ▸ hy))
          obtain ⟨w, hw, perm⟩ := ih htail hc hlen hsub
          exact ⟨w, List.mem_append_right _ hw, perm⟩

/-- No ordering assumption on the code is required. -/
theorem complete {k : Nat} {c : List Vertex}
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (Four.digits a) (Four.digits b))) (hlen : c.length = k) :
    ∃ i : Fin (vertices k).size, c.Perm (vertices k)[i] := by
  obtain ⟨w, hw, perm⟩ := enumerate_complete (pool := List.finRange 81) (fuel := 81)
    (by simp) hc hlen (by simp)
  have mem : w ∈ vertices k := by simpa [vertices] using hw
  obtain ⟨i, hi, eq⟩ := Array.getElem_of_mem mem
  exact ⟨⟨i,hi⟩, eq ▸ perm⟩

end EditCode.FourCatalogue
