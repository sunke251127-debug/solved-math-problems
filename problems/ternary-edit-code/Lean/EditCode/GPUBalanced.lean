import EditCode.GPUAssembly
import EditCode.MatrixDominance

namespace EditCode.GPU
open ProfileCensus

private theorem sum_relabel (f : Digit → Nat) (a : Axes) (ha : a ∈ axes) :
    f (relabel a 0) + f (relabel a 1) + f (relabel a 2) = f 0 + f 1 + f 2 := by
  simp [axes] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [relabel] <;> omega

private theorem balanced_transform {m : Matrix3} (hm : Balanced m) (a : Axes) (ha : a ∈ axes)
    (t : Bool) : Balanced (transform m a t) := by
  cases t with
  | false =>
    constructor
    · intro i
      exact (sum_relabel (m (relabel a i)) a ha).trans (hm.1 (relabel a i))
    · intro j
      exact (sum_relabel (fun i => m i (relabel a j)) a ha).trans (hm.2 (relabel a j))
  | true =>
    constructor
    · intro i
      exact (sum_relabel (fun j => m j (relabel a i)) a ha).trans (hm.2 (relabel a i))
    · intro j
      exact (sum_relabel (m (relabel a j)) a ha).trans (hm.1 (relabel a j))

theorem balanced_impossible_of_resolved (check : ∀ i ∈ List.range MatrixJobs.jobs.length, ResolvedAt i)
    (xs : List Word) (hc : ValidCode xs) : ¬ Balanced (endMatrix xs) := by
  intro hm
  let m := endMatrix xs
  let q := representative (cornersOf m)
  have bounds := endMatrix_le_seven xs hc
  have hk := matrixPeak_range hm bounds
  have hq : q ∈ fixedProfiles (matrixPeak m) := fixed_of_mem hk.1 hk.2 (covers hm bounds)
  have cell := Five.Kernel.balanced_cell_le_six hc hm
  have six : matrixPeak m ≤ 6 := by
    simp only [m,matrixPeak,max3,Nat.max_le]
    exact ⟨⟨cell 0 0,cell 0 1,cell 0 2⟩,⟨cell 1 0,cell 1 1,cell 1 2⟩,cell 2 0,cell 2 1,cell 2 2⟩
  have exclude (ys : List Word) (valid : ValidCode ys) : endMatrix ys ≠ q.matrix := by
    by_cases known : Remaining.sixSix q
    · obtain ⟨d,hd,e⟩ := known
      rw [e]
      exact MatrixSearch.Native.no_six_six hd valid
    · exact profiles_of_resolved check _ hk.1 six q hq known ys valid
  rcases representative_image (cornersOf m) with unmoved | ⟨a,ha,t,change⟩
  · apply exclude xs hc
    simpa only [q,unmoved] using (recover_matrix hm).symm
  · obtain ⟨ys,valid,_,moved⟩ := MatrixDominance.realize_transform a ha t xs hc
    apply exclude ys valid
    change endMatrix ys = (representative (cornersOf m)).matrix
    rw [change,recover_matrix hm]
    exact moved.trans (recover_matrix (balanced_transform hm a ha t)).symm

end EditCode.GPU
