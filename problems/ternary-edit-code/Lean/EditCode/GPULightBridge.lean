import EditCode.GPULight
import EditCode.GPUReplay

namespace EditCode.GPULight
open MatrixJobs (Job jobs)
open CatalogueSearch (Slot)

private def describe : Job → Descriptor
  | .profile p => .profile p.a p.b p.c p.d
  | .anchor w => .anchor w.val

private theorem validated : jobs.map describe = descriptors.toList := by native_decide

private theorem at_job (i : Nat) :
    descriptors[i]? = (jobs[i]?).map describe := by
  have e := congrArg (fun ds : List Descriptor => ds[i]?) validated
  simpa only [List.getElem?_map,Array.getElem?_toList] using e.symm

private theorem size_validated : ∀ k : Fin 8, sizes[k.val] = (FourCatalogue.vertices k.val).size := by
  native_decide

private theorem compatible (j : Job) : (setup (describe j)).problem = (GPU.setup j).problem ∧
    (setup (describe j)).domains = (GPU.setup j).domains := by
  cases j with
  | profile p => cases p; exact ⟨rfl,rfl⟩
  | anchor w => exact ⟨rfl,rfl⟩

theorem blocked_of_check {i : Nat} {s : Slot} {lo hi : Nat} {bytes : ByteArray}
    (h : check i s lo hi bytes = true) : GPU.Blocked i s lo hi := by
  intro j eq m low high
  have desc : descriptors[i]? = some (describe j) := by rw [at_job,eq]; rfl
  have yes := h
  rw [check_of_get desc, (compatible j).1, (compatible j).2] at yes
  exact Bool.noConfusion (yes.symm.trans (GPU.verify_reject bytes m low high))

private theorem limit_eq (i : Nat) (s : Slot) : limit i s = GPU.limit i s := by
  unfold limit GPU.limit
  rw [at_job]
  cases h : jobs[i]? with
  | none => rfl
  | some j =>
    simp only [Option.map_some,Option.getD_some]
    rw [size_validated]
    simp only [Catalogue.bank,Vector.getElem_ofFn,CatalogueData.buildCatalog]
    cases j with
    | profile p => cases p; rfl
    | anchor w => rfl

theorem finish {i : Nat} {s : Slot} {hi : Nat} (h : GPU.Blocked i s 0 hi)
    (cap : limit i s ≤ hi) : GPU.ResolvedAt i := GPU.finish h ((limit_eq i s) ▸ cap)

end EditCode.GPULight
