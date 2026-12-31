import PanelKeys
import PierBook

/-! A cubic coordinate sum may coincide on different 27-cell wings. Use a power of two for each position, and explicitly verify distinct residues on every list. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Cliff
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

def bit (p : Pt) : ℕ := 2^field p
def code (x : Panel) := (x.cells.map bit).sum

theorem slots_free (m : ℕ) (p : vacant ((L.map code).map (· % m)) 0=true) :
    (L.map code).Nodup :=
  (vacant_sound p).1.of_map _

structure Names (L : List Panel) : Prop where
  positions : (L.map Panel.ix).Nodup
  keys : (L.map code).Nodup
  cells : ∀ x ∈ L, x.cells.Nodup

theorem Names.number (q : Names L) (i : x ∈ L) (j : y ∈ L)
    (e : x.cells.toFinset=y.cells.toFinset) : x.ix=y.ix := by
  have r := congrArg (fun U : Finset Pt => ∑ p ∈ U, bit p) e
  dsimp only at r
  rw [List.sum_toFinset _ (q.cells _ i),List.sum_toFinset _ (q.cells _ j)] at r
  exact congrArg Panel.ix (identify q.keys i j r)

end Grow.Saddle.Gauge.Cliff
end Hex.Honey
