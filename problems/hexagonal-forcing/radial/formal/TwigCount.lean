import TwigStep
import RookOneA0Marks

/-! Exactly eight windows remain on the new side away from the hinge. Calibrate once with a realizable optimum, then transport by a chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

def piece : Finset Pt := insert 0 tile

theorem piece_map (g : Pose) : piece.image g.map=outer g 1 := by
  rw [piece,image_insert,outer,one_step]
  rfl

theorem away_count (h : 3≤k) (a : Optimal A k) (w : X ∈ windows A) (g : o ∈ X) :
    (away A o).card+1=2*k := by
  have b : Good A := ⟨_,h,a⟩
  have z : windows A=insert X (away A o) := by
    ext Y
    rw [mem_insert,away,mem_filter]
    constructor
    · intro f
      by_cases r : o ∈ Y
      · exact Or.inl (b.unique f w r g)
      exact Or.inr ⟨f,r⟩
    rintro (rfl|t)
    · exact w
    exact t.1
  have y : X ∉ away A o := fun v => (mem_filter.mp v).2 g
  rw [← window_count h a,z,card_insert_of_notMem y]

theorem piece_count (c : Step A g) (d : 3≤k)
    (a : Optimal A k) (v : Optimal (A ∪ ray g 1) (k+4*1)) :
    (away piece 0).card=8 := by
  have l := away_count d a c.mouth.window c.mouth.start
  rw [← c.union] at v
  have r := away_count (by omega) v c.joint_info.1 (hinge_in g)
  have o : Good (A ∪ outer g 1) := by rw [c.union];exact c.live
  obtain ⟨s,h⟩ := c.dock.split o
  rw [s,card_union_of_disjoint h] at r
  have z := carry_away g.chart piece 0
  have inj : Function.Injective (fun X : Finset Pt => X.image g.chart.f) := by
    intro U V h
    have w := congrArg (fun X : Finset Pt => X.image g.chart.inverse.f) h
    simpa only [g.chart.unimage] using w
  have t := congrArg Finset.card z
  rw [card_image_of_injective _ inj,funext g.action,piece_map] at t
  change (away (outer g 1) (tip g)).card=(away piece 0).card at t
  rw [t] at r
  omega

theorem eight_windows : (away piece 0).card=8 := by
  let g := RookOneA0.g0
  have b : Base RookOneA0.base.toFinset [g,RookOneA0.g1] 9 := RookOneA0.marked
  have s : Step RookOneA0.base.toFinset g :=
    ⟨b.plan.good,b.plan.sub List.mem_cons_self,b.marks _ List.mem_cons_self,
      b.plan.clear _ List.mem_cons_self 1,(b.plan.next 1).good⟩
  exact piece_count s (by decide) b.plan.opt (b.plan.next 1).opt

end Radial
end Hex.Honey
