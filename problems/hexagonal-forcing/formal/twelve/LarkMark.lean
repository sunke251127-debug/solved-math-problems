import LarkTray
import LarkCode
import TrioShort

/-! A third, nested side certifies uniqueness of the two external sides, so the centre and the two marked contacts are intrinsic. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Heron
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

theorem Rack.arm (r : Rack D t Q M) (j : y ∈ M) : Trio.Arm D t y.cells.toFinset 44 :=
  ⟨r.gift.prints _ j,r.board.far j,(r.board.fit _ j).flat.linked,r.board.free j,r.board.len j⟩

theorem marks (l : Trio.Arm D s X n) (r : Trio.Arm D t Y 44)
    (d : Posts D s) (e : Posts D t) (a : cap s ⊆ D.toFinset) (b : cap t ⊆ D.toFinset)
    (g : Apart (cap s) (cap t)) (w : Apart X Y)
    (p : Yield (cap t ∪ Y) Y 33 1) (c : n=22 ∨ n=18)
    (h : Optimal (D.toFinset ∪ X ∪ Y) 10) :
    Directed n 44 (D.toFinset ∪ X ∪ Y) D s t X Y ∧
    0<(read (D.toFinset ∪ X ∪ Y) 33).card ∧ 0<(read (D.toFinset ∪ X ∪ Y) 46).card ∧
    0<(read (D.toFinset ∪ X ∪ Y) (2+n)).card := by
  have x := d.slot.ray a g l.hooks l.far r.far w l.linked
  have y := e.slot.ray b g.symm r.hooks r.far l.far w.symm r.linked
  have z := (p.limb b r.far w.symm).count
  rw [union_right_comm] at y z
  have lx : (cap s ∪ X).card=2+n := by
    rw [card_union_of_disjoint (Disjoint.mono_left a l.free),d.2.2.2.2,l.length]
  have ly : (cap t ∪ Y).card=46 := by
    rw [card_union_of_disjoint (Disjoint.mono_left b r.free),e.2.2.2.2,r.length]
  have o := card_pos.mpr ⟨_,x.here lx⟩
  have f := card_pos.mpr ⟨_,y.here ly⟩
  refine ⟨⟨?_,l.length,r.length,by omega⟩,z,f,o⟩
  refine make_pair x y (card_pos.mp (by rw [d.2.2.2.2];decide))
    (card_pos.mp (by rw [e.2.2.2.2];decide)) g.disj l.free r.free lx ly ?_
  obtain ⟨_,k,m,_⟩ := (recognize h).1.2.2 z f
  apply (card_union_le _ _).trans
  rcases c with rfl|rfl
  · change (read _ 24).card+(read _ 46).card≤2
    omega
  change (read _ 20).card+(read _ 46).card≤2
  omega

end Grow.Saddle.Gauge.Heron
end Hex.Honey
