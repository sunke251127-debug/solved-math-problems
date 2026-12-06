import EditCode.Remaining
import EditCode.MatrixExtra
import EditCode.UniformAnchor

namespace EditCode.MatrixJobs

open MatrixSearch (cell)

inductive Job where
  | profile (p : Corners)
  | anchor (w : Word)

def Job.check : Job → Bool
  | .profile p => !MatrixBits.test p.matrix
  | .anchor w => !MatrixShard.test MatrixShard.uniform w

def flat : Corners := ⟨4,4,4,4⟩
def seven := (List.range 7).map (fun d => (⟨0,6,6,d⟩ : Corners))
def anchors := ((List.finRange 729).filter (fun w : Word =>
  cell w == (0,0) && decide (w.val < 162))).reverse

def profiles (k : Nat) := (ProfileCensus.fixedProfiles k).filter fun p =>
  decide (p ≠ flat ∧ p ∉ seven ∧ p ∉ MatrixBits.Native.extraCases)

def jobs : List Job := ((profiles 6).map .profile ++ anchors.map .anchor) ++
  ((profiles 5 ++ profiles 4).map .profile)

def atIndex (i : Nat) := (jobs[i]?.map Job.check).getD true

private theorem flat_matrix : flat.matrix = MatrixShard.uniform := by
  funext i j
  exact (by decide : ∀ i j, flat.matrix i j = MatrixShard.uniform i j) i j

theorem checked_of_indices (h : ∀ i ∈ List.range jobs.length, atIndex i = true) :
    ∀ j ∈ jobs, j.check = true := by
  intro j hj
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hj
  have hit := h i (List.mem_range.mpr hi)
  simpa [atIndex,List.getElem?_eq_getElem hi,eq] using hit

theorem exact_of_checks (n13 : Remaining.NoZeroSection 13)
    (n14 : Remaining.NoZeroSection 14)
    (checked : ∀ j ∈ jobs, j.check = true) :
    (∃ xs : List Word, ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) := by
  apply Remaining.exact_of_remaining n13 n14
  intro k lo hi q hq absent xs hv
  by_cases hf : q = flat
  · subst q
    rw [flat_matrix]
    apply UniformAnchor.uniform_excluded_of_54 _ hv
    intro w hw hs
    have ha : w ∈ anchors := by simp [anchors,hw,hs]
    have mem : Job.anchor w ∈ jobs := by
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨w,ha,rfl⟩
    simpa [Job.check] using checked _ mem
  · by_cases he : q ∈ MatrixBits.Native.extraCases
    · exact MatrixBits.Native.extra_excluded he hv
    · have skip : q ∉ seven := by
        intro h
        obtain ⟨d,hd,e⟩ := List.mem_map.mp h
        exact absent ⟨d,List.mem_range.mp hd,e.symm⟩
      have hp : q ∈ profiles k := List.mem_filter.mpr ⟨hq,decide_eq_true ⟨hf,skip,he⟩⟩
      have mem : Job.profile q ∈ jobs := by
        have cases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases cases with rfl|rfl|rfl <;> simp [jobs,hp]
      apply MatrixBits.excludes _ hv
      simpa [Job.check] using checked _ mem

theorem length_jobs : jobs.length = 123 := by native_decide

end EditCode.MatrixJobs
