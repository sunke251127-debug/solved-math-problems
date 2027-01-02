import ShoreHooks
import ShoreBook
import ShoreOrders
import PlateJoin

/-! For two equal side lengths in the ten-port table, the geometry and the lower bound suffice to recover the entire weighted frame. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores Books
variable {a : ℕ}

def Posts (D : List Pt) (s : Seat) :=
  s.1 ∈ D.toFinset ∧ s.1 ∉ cap s ∧ (∀ p ∈ cap s, Adj s.1 p) ∧
    Pendants.BoundaryAt D.toFinset (cap s) s.1 ∧ (cap s).card=2

instance (D : List Pt) (s : Seat) : Decidable (Posts D s) := by
  unfold Posts Pendants.BoundaryAt
  infer_instance

theorem Posts.slot (w : Posts D s) : Shores.Slot D.toFinset (cap s) s.1 :=
  ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1⟩

def OfTree (a : ℕ) (A : Finset Pt) := Exhibits A (sheet a)

theorem attach (h : TwinSize (2+n) a)
    (ok : Optimal (D.toFinset ∪ X ∪ Y) 10)
    (j : Posts D s) (r : Posts D t)
    (u : cap s ⊆ D.toFinset) (v : cap t ⊆ D.toFinset)
    (f : Apart (cap s) (cap t))
    (l : Hooks s.1 (cap s) X) (m : Hooks t.1 (cap t) Y)
    (b : Apart (D.toFinset \ cap s) X) (c : Apart (D.toFinset \ cap t) Y)
    (p : Apart X Y)
    (i : Flat (cap s ∪ X)) (o : Flat (cap t ∪ Y))
    (e : Disjoint D.toFinset X) (w : Disjoint D.toFinset Y)
    (g : X.card=n) (y : Y.card=n) :
    OfTree a (D.toFinset ∪ X ∪ Y) ∧ Seal (2+n) (2+n) (D.toFinset ∪ X ∪ Y) D s t X Y := by
  have left := j.slot.ray u f l b c p i.linked
  have right := r.slot.ray v f.symm m c b p.symm o.linked
  rw [union_right_comm] at right
  have z := j.2.2.2.2
  have q := r.2.2.2.2
  refine twin_assembly h ok left right (card_pos.mp (by omega)) (card_pos.mp (by omega))
    f.disj e w ?_ ?_
  · rw [card_union_of_disjoint (Disjoint.mono_left u e),z,g]
  rw [card_union_of_disjoint (Disjoint.mono_left v w),q,y]

end Grow.Saddle.Gauge

end Hex.Honey
