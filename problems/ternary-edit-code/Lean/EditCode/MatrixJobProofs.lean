import EditCode.MatrixJobs
import EditCode.Catalogue

namespace EditCode.MatrixJobs

/-- Each matrix job states its mathematical exclusion. An anchor job keeps its
    original finite-neighborhood decision, so old and new proofs can be mixed. -/
def Resolved : Job → Prop
  | .profile p => ∀ {xs : List Word}, ValidCode xs → endMatrix xs ≠ p.matrix
  | .anchor w => MatrixShard.test MatrixShard.uniform w = false

def ResolvedAt (i : Nat) := ∀ j : Job, jobs[i]? = some j → Resolved j

theorem resolved_of_check {j : Job} (h : j.check = true) : Resolved j := by
  cases j with
  | profile p => exact fun hc => MatrixBits.excludes (by simpa [Job.check] using h) hc
  | anchor w => simpa [Job.check,Resolved] using h

theorem resolvedAt_of_check {i : Nat} (h : atIndex i = true) : ResolvedAt i := by
  intro j e
  exact resolved_of_check (by simpa [atIndex,e] using h)

def catalogCheck : Job → Bool
  | .profile p => !Catalogue.test p.matrix
  | .anchor w => !MatrixShard.test MatrixShard.uniform w

def catalogAt (i : Nat) := (jobs[i]?.map catalogCheck).getD true

theorem resolvedAt_of_catalog {i : Nat} (h : catalogAt i = true) : ResolvedAt i := by
  intro j e
  have ok : catalogCheck j = true := by simpa [catalogAt,e] using h
  cases j with
  | profile p => exact fun {_} hc => Catalogue.excludes (by simpa [catalogCheck] using ok) hc
  | anchor w => simpa [catalogCheck,Resolved] using ok

private theorem flat_eq : flat.matrix = MatrixShard.uniform := by
  funext i j
  exact (by decide : ∀ i j, flat.matrix i j = MatrixShard.uniform i j) i j

theorem exact_of_resolved (n13 : Remaining.NoZeroSection 13) (n14 : Remaining.NoZeroSection 14)
    (check : ∀ i ∈ List.range jobs.length, ResolvedAt i) :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) := by
  have each (j : Job) (hj : j ∈ jobs) : Resolved j := by
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hj
    apply check i (List.mem_range.mpr hi) j
    simp [List.getElem?_eq_getElem hi,eq]
  apply Remaining.exact_of_remaining n13 n14
  intro k lo hi p hp absent xs hc
  by_cases hf : p = flat
  · subst p
    rw [flat_eq]
    apply UniformAnchor.uniform_excluded_of_54 _ hc
    intro w hw hsmall
    have inside : w ∈ anchors := by simp [anchors,hw,hsmall]
    exact each (.anchor w) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨w,inside,rfl⟩)))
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
      exact each (.profile p) job hc

end EditCode.MatrixJobs
