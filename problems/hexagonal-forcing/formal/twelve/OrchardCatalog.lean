import OrchardBounds
import OrchardHidden0
import OrchardHidden1
import OrchardHidden2
import OrchardHidden3
import OrchardHidden4
import OrchardHidden5
import OrchardHidden6
import OrchardHidden7
import OrchardLabel0
import OrchardLabel1
import OrchardLabel2
import OrchardLabel3
import OrchardLabel4
import OrchardLabel5
import OrchardLabel6
import OrchardLabel7

/-! All fixed-query budgets on all subsets are specified by small forbidden sets. Each threshold is proved both ways. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Orchard
open Sections Estuary Estuary.Lagoon Canopy Skeleton
variable {S T : Set ℕ} {l w domain : List ℕ} {book : ℕ → List Capsule}
  {s : Finset ℕ} {b : Bool} {n m : ℕ} {X Y : Tests}

open Canopy.Recovery

def depth (b : Bool) := if b then 2 else 6

def obstructions : Bool → ℕ → Tests
  | false, 0 => Hidden0.blocked
  | false, 1 => Hidden1.blocked
  | false, 2 => Hidden2.blocked
  | false, 3 => Hidden3.blocked
  | false, 4 => Hidden4.blocked
  | false, 5 => Hidden5.blocked
  | false, 6 => Hidden6.blocked
  | false, 7 => Hidden7.blocked
  | true, 0 => Label0.blocked
  | true, 1 => Label1.blocked
  | true, 2 => Label2.blocked
  | true, 3 => Label3.blocked
  | true, 4 => Label4.blocked
  | true, 5 => Label5.blocked
  | true, 6 => Label6.blocked
  | true, 7 => Label7.blocked
  | _, _ => []

theorem empty (v : 8≤n) : obstructions b n=[] := by
  unfold obstructions
  split <;> first | rfl | omega

theorem small : Small (obstructions b n) (depth b) := by
  by_cases h : 8≤n
  · rw [empty h]
    simp [Small]
  have c : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  cases b <;> rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Hidden0.short
  · exact Hidden1.short
  · exact Hidden2.short
  · exact Hidden3.short
  · exact Hidden4.short
  · exact Hidden5.short
  · exact Hidden6.short
  · exact Hidden7.short
  · exact Label0.short
  · exact Label1.short
  · exact Label2.short
  · exact Label3.short
  · exact Label4.short
  · exact Label5.short
  · exact Label6.short
  · exact Label7.short

theorem answer (a : Survey atlasAt Recovery.domain) (h : Admitted S) :
    Budget b S n ↔ Avoid S (obstructions b n) := by
  by_cases v : 8≤n
  · rw [empty v]
    exact iff_of_true (raise (easy a h) v) (by simp [Avoid,Includes])
  have c : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  cases b <;> rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Hidden0.solve a S h
  · exact Hidden1.solve a S h
  · exact Hidden2.solve a S h
  · exact Hidden3.solve a S h
  · exact Hidden4.solve a S h
  · exact Hidden5.solve a S h
  · exact Hidden6.solve a S h
  · exact Hidden7.solve a S h
  · exact Label0.solve a S h
  · exact Label1.solve a S h
  · exact Label2.solve a S h
  · exact Label3.solve a S h
  · exact Label4.solve a S h
  · exact Label5.solve a S h
  · exact Label6.solve a S h
  · exact Label7.solve a S h

theorem short_test (a : Survey atlasAt Recovery.domain) (h : Admitted S) :
    Budget b S n ↔ ∀ l : List ℕ, l.length ≤ depth b → Members l ⊆ S →
      Budget b (Members l) n :=
  locality small (fun _ => answer a) h

end Orchard

end Hex.Honey.Books
