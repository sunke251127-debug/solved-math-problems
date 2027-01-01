import RookOneA0Marks
import RookProbeMarks

/-! Calibrate the contribution from a single extra piece. Two checked starting boards describe the very same unbounded strip, with one piece reassigned. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {G : List Pose}

theorem Base.stretch {u : Pose} (c : Base A (g::G) k) (i : u ∈ G)
    (n m : ℕ) (t : Gauge) (l : LinearPair t) :
    value (A ∪ ray g n) [(tip u,m)] t =
      value A [(tip g,35*n),(tip u,m)] t + addition n (A.card+35*n+m) t := by
  have h : OnBoard (A \ (outlet g).area) [(tip u,m)] := by
    intro b r
    obtain rfl := List.mem_singleton.mp r
    have d := (List.pairwise_cons.mp c.plan.pair).1 _ i
    exact mem_sdiff.mpr ⟨c.plan.sub (List.mem_cons_of_mem _ i) (tip_in u),
      fun q => disjoint_left.mp d.1.disj q (tip_in u)⟩
  simpa only [loadSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using c.plan.at_once (c.marks g List.mem_cons_self) h t l n

namespace Probe
open ThreeArms (rise)
open RookOneA0

set_option maxRecDepth 24000 in
theorem compare_sets (n : ℕ) :
    base.toFinset ∪ ray g0 (n+1)=RookProbe.base.toFinset ∪ ray RookProbe.g0 n := by
  have a : base.toFinset ∪ head g0=RookProbe.base.toFinset := by decide +kernel
  have b : rise (stride g0) (head g0)=head RookProbe.g0 := by decide +kernel
  have c : stride g0=stride RookProbe.g0 := by decide +kernel
  rw [ray,column,← union_assoc,a,lift_column,b,c]
  rfl

theorem compare (n m : ℕ) (t : Gauge) (l : LinearPair t) :
    value base.toFinset [(tip g0,35*(n+1)),(tip g1,m)] t +
        addition (n+1) (110+35*n+m) t =
      value RookProbe.base.toFinset [(tip RookProbe.g0,35*n),(tip RookProbe.g1,m)] t +
        addition n (110+35*n+m) t := by
  have f : Base base.toFinset [g0,g1] 9 := marked
  have z : Base RookProbe.base.toFinset [RookProbe.g0,RookProbe.g1] 13 := RookProbe.marked
  have a := f.stretch (u:=g1) List.mem_cons_self (n+1) m t l
  have b := z.stretch (u:=RookProbe.g1) List.mem_cons_self n m t l
  rw [compare_sets,show base.toFinset.card=75 by decide +kernel,
    show 75+35*(n+1)=110+35*n by omega] at a
  rw [show RookProbe.base.toFinset.card=110 by decide +kernel] at b
  exact a.symm.trans b

end Probe

end Radial
end Hex.Honey
