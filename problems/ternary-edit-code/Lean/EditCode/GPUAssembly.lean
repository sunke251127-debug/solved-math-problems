import EditCode.GPUReplay

namespace EditCode.GPU
open MatrixJobs

private theorem flat_eq : flat.matrix = MatrixShard.uniform := by
  funext i j
  exact (by decide : ∀ i j, flat.matrix i j = MatrixShard.uniform i j) i j

theorem profiles_of_resolved (check : ∀ i ∈ List.range jobs.length, GPU.ResolvedAt i) :
    ∀ k, 4 ≤ k → k ≤ 6 → ∀ p ∈ ProfileCensus.fixedProfiles k, ¬Remaining.sixSix p →
      ∀ xs : List Word, ValidCode xs → endMatrix xs ≠ p.matrix := by
  have each (j : Job) (hj : j ∈ jobs) : ∀ xs : List Word, ValidCode xs → ¬ Realizes xs j := by
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hj
    apply check i (List.mem_range.mpr hi) j
    simp [List.getElem?_eq_getElem hi,eq]
  intro k lo hi p hp absent xs hc
  by_cases hf : p = flat
  · subst p
    rw [flat_eq]
    intro hm
    obtain ⟨first,hfirst,small⟩ := UniformAnchor.uniform_needs_small_anchor hc hm
    let vals := (MatrixSearch.group xs (0,0)).map Fin.val
    have hv : first.val ∈ vals := List.mem_map.mpr ⟨first,hfirst,rfl⟩
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.min_mem (List.ne_nil_of_mem hv))
    have mem := List.mem_filter.mp hw
    have origin : MatrixSearch.cell w = (0,0) := beq_iff_eq.mp mem.2
    have bound : w.val < 162 := eq ▸ Nat.lt_of_le_of_lt (List.min_le_of_mem hv) small
    have inside : w ∈ anchors := by simp [anchors,origin,bound]
    have member : Job.anchor w ∈ jobs := List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨w,inside,rfl⟩))
    apply each (.anchor w) member xs hc
    refine ⟨hm,mem.1,origin,?_⟩
    intro v inXs same
    change w.val ≤ v.val
    rw [eq]
    exact List.min_le_of_mem (l := vals)
      (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨inXs,by simp [same,origin]⟩,rfl⟩)
  · by_cases he : p ∈ MatrixBits.Native.extraCases
    · exact MatrixBits.Native.extra_excluded he hc
    · have skip : p ∉ seven := by
        intro h
        obtain ⟨d,hd,e⟩ := List.mem_map.mp h
        exact absent ⟨d,List.mem_range.mp hd,e.symm⟩
      have member : p ∈ profiles k := List.mem_filter.mpr ⟨hp,decide_eq_true ⟨hf,skip,he⟩⟩
      have job : Job.profile p ∈ jobs := by
        have ks : k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases ks with rfl|rfl|rfl <;> simp [jobs,member]
      exact each (.profile p) job xs hc

theorem exact_of_resolved (n13 : Remaining.NoZeroSection 13) (n14 : Remaining.NoZeroSection 14)
    (check : ∀ i ∈ List.range jobs.length, GPU.ResolvedAt i) :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) := by
  exact Remaining.exact_of_remaining n13 n14 (profiles_of_resolved check)

end EditCode.GPU
