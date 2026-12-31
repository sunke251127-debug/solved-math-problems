import DeltaBook
import SurfTables
import SurfLookup
import OneMass

/-! Compute every unrooted histogram entry from the certified windows. Coordinates can be moved into any convenient lookup box. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
def counts (r : Ticket) := r.blocks.map fun u => u.2.length

def tally (m : ℕ) (V : List ℕ) := (V.map fun n => if n=m then 1 else 0 : List ℕ).sum

theorem ticket_score (m : ℕ) (a : Good A) (v : r.Valid A) :
    Harbors.score A r.room 0 (hit m)=tally m (counts r) := by
  rw [Harbors.score,v.2.2.2.2.1,List.sum_toFinset _ v.2.2.2.1]
  unfold tally counts Ticket.pins
  rw [List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b i
  have l := congrArg Prod.fst (v.read a i)
  change (basin A r.room b.1).card=b.2.length at l
  simp only [Function.comp_apply,hit,l]

theorem table_flat (m : ℕ) (R : List Ticket) :
    tally m (R.flatMap counts)=(R.map fun r => tally m (counts r)).sum := by
  induction R with
  | nil => rfl
  | cons x L ih => simp [tally] at ih ⊢;rw [ih]

theorem table_read (m : ℕ) (f : FullMap A k R) {V : List ℕ}
    (g : (R.flatMap counts).Perm V) :
    (Shores.read A m).card=tally m V := by
  have a : Good A := ⟨k,f.low,f.opt⟩
  rw [a.census 0 m,← f.exact,drawn,List.sum_toFinset _ f.unique,List.map_map,
    ← show tally m (R.flatMap counts)=tally m V from (g.map _).sum_eq,table_flat]
  exact congrArg List.sum (List.map_congr_left (fun r i => ticket_score m a (f.checked r i)))

theorem shift_sheet {L Z : List Pt} {o : Pt} (e : L.map (fun x => o+x)=Z) :
    Congruent L.toFinset Z.toFinset := by
  have h : translated L.toFinset o=Z.toFinset := by
    rw [← e,translated]
    ext x
    simp only [mem_image,List.mem_toFinset,List.mem_map]
  exact ⟨_,(⟨o,0,false⟩ : Pose).chart,h.symm⟩

end Shores.Delta
end Hex.Honey
