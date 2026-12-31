import CrestTray
import CrestCode
import CrestTrace
import TrioShort

/-! The 24-cell branch outside the longer attachment is uniquely recognizable even when it is a second branch of this size. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Swift
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

theorem Rack.arm (r : Rack D t Q M) (j : y ∈ M) : Trio.Arm D t y.cells.toFinset 44 :=
  ⟨r.gift.prints _ j,r.board.far j,(r.board.fit _ j).flat.linked,r.board.free j,r.board.len j⟩

theorem marks (l : Trio.Arm D s X n) (r : Trio.Arm D t Y 44)
    (d : Posts D s) (e : Posts D t) (a : cap s ⊆ D.toFinset) (b : cap t ⊆ D.toFinset)
    (g : Apart (cap s) (cap t)) (w : Apart X Y)
    (p : Yield (cap t ∪ Y) Y 24 1)
    (h : Optimal (D.toFinset ∪ X ∪ Y) 10) :
    (n=22 → Shores.Trace 24 46 (D.toFinset ∪ X ∪ Y) D.toFinset (cap s) (cap t) X Y ∧
      OfTree 14 (D.toFinset ∪ X ∪ Y)) ∧
    (n=18 → Directed n 44 (D.toFinset ∪ X ∪ Y) D s t X Y ∧
      0<(read (D.toFinset ∪ X ∪ Y) 24).card ∧ 0<(read (D.toFinset ∪ X ∪ Y) 46).card ∧
      0<(read (D.toFinset ∪ X ∪ Y) 20).card) := by
  have x := d.slot.ray a g l.hooks l.far r.far w l.linked
  have y := e.slot.ray b g.symm r.hooks r.far l.far w.symm r.linked
  have z := p.limb b r.far w.symm
  rw [union_right_comm] at y z
  have lx : (cap s ∪ X).card=2+n := by
    rw [card_union_of_disjoint (Disjoint.mono_left a l.free),d.2.2.2.2,l.length]
  have ly : (cap t ∪ Y).card=46 := by
    rw [card_union_of_disjoint (Disjoint.mono_left b r.free),e.2.2.2.2,r.length]
  have o := card_pos.mpr ⟨_,x.here lx⟩
  have f := card_pos.mpr ⟨_,y.here ly⟩
  have i := card_pos.mp (show 0<(cap s).card by rw [d.2.2.2.2];decide)
  have j := card_pos.mp (show 0<(cap t).card by rw [e.2.2.2.2];decide)
  obtain ⟨⟨k,t',u⟩,labels⟩ := recognize h
  constructor
  · rintro rfl
    have left : Yield (D.toFinset ∪ X ∪ Y) (cap s ∪ X) 24 1 := by
      refine ⟨{cap s ∪ X},by simp,?_⟩
      intro K h₀
      obtain rfl := mem_singleton.mp h₀
      exact ⟨x.here lx,Subset.refl _⟩
    have m := (left.sum z (disjoint_union_left.mpr
      ⟨Disjoint.mono_left a r.free,w.disj⟩) (by decide)).count
    exact ⟨trace_of_pair x y i j g.disj a l.free r.free lx ly z (by have := (u f).1;omega) k,
      labels.2.1.mp ⟨f,m⟩⟩
  rintro rfl
  refine ⟨⟨?_,l.length,r.length,by decide⟩,z.count,f,o⟩
  exact make_pair x y i j g.disj l.free r.free lx ly ((card_union_le _ _).trans (add_le_add t' k))

end Grow.Saddle.Gauge.Swift
end Hex.Honey
