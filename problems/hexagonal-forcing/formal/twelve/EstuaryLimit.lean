import EstuaryOrder3
import EstuaryOrder4
import EstuaryOrder5
import EstuaryOrder6
import EstuaryOrder7
import EstuaryOrder8
import EstuaryOrder9
import EstuaryOrder11
import EstuaryOrder12
import EstuaryOrder13
import CutDetect

/-! All weighted incidence trees of orders three through thirteen are identifiable from at most seven directed counts when the order is given. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

def readTen := [2,20,33,51,64,81]

theorem ten : Sufficient 10 readTen ∧ Reconstructs 10 := by
  have r : Resolves readTen.toFinset :=
    ((resolving_small (s:=readTen.toFinset)).mpr ⟨by decide +kernel,readTen,by decide +kernel,rfl⟩).1
  constructor
  · intro D E p q
    simpa only [List.mem_toFinset] using resolves_iff r p q
  intro D E p q
  exact ⟨fun t => funext (invariant p q t),fun e =>
    r p q (fun m _ => congrFun e m)⟩

def readings : ℕ → List ℕ
  | 3 => K3.assays
  | 4 => K4.assays
  | 5 => K5.assays
  | 6 => K6.assays
  | 7 => K7.assays
  | 8 => K8.assays
  | 9 => K9.assays
  | 11 => K11.assays
  | 12 => K12.assays
  | 13 => K13.assays
  | 10 => readTen
  | _ => []

theorem by_order (l : 3≤k) (u : k≤13) :
    Sufficient k (readings k) ∧ Reconstructs k := by
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact K3.known
  · exact K4.known
  · exact K5.known
  · exact K6.known
  · exact K7.known
  · exact K8.known
  · exact K9.known
  · exact ten
  · exact K11.known
  · exact K12.known
  · exact K13.known

theorem short_queries (l : 3≤k) (u : k≤13) :
    (readings k).length≤7 ∧ Sufficient k (readings k) := by
  refine ⟨?_,(by_order l u).1⟩
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Estuary

end Hex.Honey.Books
