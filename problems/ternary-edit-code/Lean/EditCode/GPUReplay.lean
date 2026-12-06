import EditCode.GPUModel
import EditCode.MatrixJobProofs

namespace EditCode.GPU
open MatrixJobs (Job jobs)
open CatalogueSearch (Slot Domains Problem)
open Catalogue (bank)

structure Input where
  problem : Problem
  domains : Domains

def matrix : Job → Matrix3
  | .profile p => p.matrix
  | .anchor _ => MatrixShard.uniform

private def uniformProblem := CatalogueData.problem bank (CatalogueMatrix.quota MatrixShard.uniform)

def setup : Job → Input
  | .profile p =>
    let q := CatalogueMatrix.quota p.matrix
    ⟨CatalogueData.problem bank q,CatalogueData.initial bank q⟩
  | .anchor w => ⟨uniformProblem,Catalogue.anchoredDomains MatrixShard.uniform 0 (middleIndex w)⟩

/-- Cache each job separately. The uniform anchors also share the compatibility tables. -/
private def cached : List (Thunk Input) := jobs.map (fun j => Thunk.mk fun _ => setup j)

def check (i : Nat) (s : Slot) (lo hi : Nat) (bytes : ByteArray) : Bool :=
  match cached[i]? with
  | none => false
  | some th => verify th.get.problem th.get.domains s lo hi bytes

def limit (i : Nat) (s : Slot) := ((jobs[i]?).map (fun j =>
  bank[((CatalogueMatrix.quota (matrix j)) s).val].entries.size)).getD 0

def Blocked (i : Nat) (s : Slot) (lo hi : Nat) : Prop :=
  ∀ j : Job, jobs[i]? = some j → ∀ m : Model (setup j).problem (List.finRange 9) (setup j).domains,
    lo ≤ m.choice s → m.choice s < hi → False

theorem blocked_of_check {i : Nat} {s : Slot} {lo hi : Nat} {bytes : ByteArray}
    (h : check i s lo hi bytes = true) : Blocked i s lo hi := by
  intro j e m low high
  have yes : verify (setup j).problem (setup j).domains s lo hi bytes = true := by
    simpa [check,cached,List.getElem?_map,e] using h
  have no := verify_reject bytes m low high
  exact Bool.noConfusion (yes.symm.trans no)

theorem join {i : Nat} {s : Slot} {a b c : Nat} (left : Blocked i s a b)
    (right : Blocked i s b c) : Blocked i s a c := by
  intro j e m lo hi
  by_cases small : m.choice s < b
  · exact left j e m lo small
  · exact right j e m (Nat.le_of_not_gt small) hi

def Realizes (xs : List Word) : Job → Prop
  | .profile p => endMatrix xs = p.matrix
  | .anchor w => endMatrix xs = MatrixShard.uniform ∧ w ∈ xs ∧ MatrixSearch.cell w = (0,0) ∧
    ∀ v ∈ xs, MatrixSearch.cell v = MatrixSearch.cell w → w ≤ v

def ResolvedAt (i : Nat) : Prop := ∀ j : Job, jobs[i]? = some j →
  ∀ xs : List Word, ValidCode xs → ¬ Realizes xs j

private theorem actual {xs : List Word} (hc : ValidCode xs) (j : Job) (h : Realizes xs j) :
    ∃ m : Model (setup j).problem (List.finRange 9) (setup j).domains,
      ∀ s : Slot, m.choice s < bank[((CatalogueMatrix.quota (matrix j)) s).val].entries.size := by
  cases j with
  | profile p =>
    change endMatrix xs = p.matrix at h
    let feasible (mat : Matrix3) := ∃ d : Model (CatalogueData.problem bank (CatalogueMatrix.quota mat))
      (List.finRange 9) (CatalogueData.initial bank (CatalogueMatrix.quota mat)),
      ∀ s : Slot, d.choice s < bank[((CatalogueMatrix.quota mat) s).val].entries.size
    change feasible p.matrix
    rw [← h]
    exact model_of_code hc _ fun _ _ bound _ => CatalogueData.live bound
  | anchor w =>
    obtain ⟨hm,hw,orig,least⟩ := h
    have ends : CatalogueData.ends (0 : Slot) = (0,0) := rfl
    have mem : middleIndex w ∈ (MatrixSearch.group xs (CatalogueData.ends 0)).map middleIndex :=
      List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,by simp [ends,orig]⟩,rfl⟩
    have first (u : Word) (eq : MatrixSearch.cell u = (0,0)) : u.val / 243 = 0 :=
      congrArg Fin.val (congrArg Prod.fst eq)
    have small (z : Four.Vertex) (hz : z ∈ (MatrixSearch.group xs (CatalogueData.ends 0)).map middleIndex) :
        middleIndex w ≤ z := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hv,hcell⟩ := List.mem_filter.mp hv
      have e : MatrixSearch.cell v = (0,0) := (beq_iff_eq.mp hcell).trans ends
      have x := first w orig
      have y := first v e
      have le := least v hv (e.trans orig.symm)
      change w.val ≤ v.val at le
      change w.val / 3 % 81 ≤ v.val / 3 % 81
      omega
    let feasible (mat : Matrix3) := ∃ d : Model (CatalogueData.problem bank (CatalogueMatrix.quota mat))
      (List.finRange 9) (Catalogue.anchoredDomains mat 0 (middleIndex w)),
      ∀ s : Slot, d.choice s < bank[((CatalogueMatrix.quota mat) s).val].entries.size
    change feasible MatrixShard.uniform
    rw [← hm]
    exact anchored_model hc (0 : Slot) (middleIndex w) mem small

theorem finish {i : Nat} {s : Slot} {hi : Nat} (h : Blocked i s 0 hi)
    (cap : limit i s ≤ hi) : ResolvedAt i := by
  intro j e xs hc real
  obtain ⟨m,bound⟩ := actual hc j real
  have bound' : m.choice s < limit i s := by simpa [limit,e] using bound s
  exact h j e m (Nat.zero_le _) (Nat.lt_of_lt_of_le bound' cap)

theorem from_original {i : Nat} (old : MatrixJobs.ResolvedAt i) : ResolvedAt i := by
  intro j e xs hc real
  have closed := old j e
  cases j with
  | profile p => exact closed hc real
  | anchor w =>
    obtain ⟨hm,hw,_,least⟩ := real
    have yes := MatrixShard.complete hc hw least
    rw [hm,show MatrixShard.test MatrixShard.uniform w = false from closed] at yes
    contradiction

end EditCode.GPU
