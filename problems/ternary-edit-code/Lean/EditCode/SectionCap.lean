import EditCode.Anchored
import EditCode.Reduction

namespace EditCode

/-- A subcode of prescribed size can retain any prescribed quota from one
    symbol class. Its list ordering places those chosen entries first. -/
theorem select_with_quota {c : List Word} (hc : ValidCode c) (label : Word → Digit)
    (i : Digit) {size k : Nat} (hk : k ≤ size) (hs : size ≤ c.length)
    (hq : k ≤ symbolCount c label i) :
    ∃ sub : List Word, ValidCode sub ∧ sub.length = size ∧
      k ≤ symbolCount sub label i ∧ (∀ w ∈ sub, w ∈ c) := by
  obtain ⟨A,B,ha,hsum,hA,hB,hcross,hAm,hBm⟩ :=
    Anchored.split_hits (R := Compatible) Compatible.symm (fun w => label w == i) hc k hq
  let cut := B.take (size-k)
  have cut_sub : cut.Sublist B := List.take_sublist ..
  have hlen : cut.length = size-k := by
    simp only [cut,List.length_take]; omega
  have keep : A.filter (fun w => label w == i) = A := List.filter_eq_self.mpr (fun x hx => (hAm x hx).2)
  refine ⟨A++cut,List.pairwise_append.mpr ⟨hA,hB.sublist cut_sub,
    fun x hx y hy => hcross x hx y (cut_sub.subset hy)⟩,?_,?_,?_⟩
  · simp only [List.length_append,hlen]; omega
  · simp only [symbolCount,symbolSection,List.filter_append,keep,List.length_append,ha]
    omega
  · intro w hw
    exact (List.mem_append.mp hw).elim (fun h => (hAm _ h).1) (fun h => hBm _ (cut_sub.subset h))

theorem lift_section_cap (label : Word → Digit) {size k : Nat} (hk : k ≤ size)
    (cap : ∀ xs : List Word, ValidCode xs → xs.length = size →
      ∀ i, symbolCount xs label i < k) {c : List Word} (hc : ValidCode c)
    (hs : size ≤ c.length) (i : Digit) : symbolCount c label i < k := by
  apply Nat.lt_of_not_ge
  intro hq
  obtain ⟨sub,hv,hn,hq',_⟩ := select_with_quota hc label i hk hs hq
  exact Nat.not_lt_of_ge hq' (cap sub hv hn i)

theorem global_bound_of_section_cap (label : Word → Digit) {size k : Nat} (hk : k ≤ size)
    (cap : ∀ xs : List Word, ValidCode xs → xs.length = size →
      ∀ i, symbolCount xs label i < k) (c : List Word) (hc : ValidCode c) :
    c.length ≤ max (size-1) (3*(k-1)) := by
  by_cases hs : size ≤ c.length
  · have h0 := lift_section_cap label hk cap hc hs 0
    have h1 := lift_section_cap label hk cap hc hs 1
    have h2 := lift_section_cap label hk cap hc hs 2
    have hsum := symbolCount_sum c label
    omega
  · omega

end EditCode
