import TwigBranches
import TwigEffect
import TwigSignal

/-! Accounting at a branching tile. The two new opposite pairs use the entire rooted subtree size regardless of the number of nonempty children. -/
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
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

theorem swap_loads (A : Finset Pt) (M N : Loads) (t : Gauge) :
    value A (M++N) t=value A (N++M) t := by
  refine sum_congr rfl fun X _ => congrArg t ?_
  apply panel_congr rfl
  intro p _
  rw [add_charge,add_charge,add_comm (charge _ M)]

theorem Step.size (p : Step A g) : (A ∪ head g).card=A.card+35 := by
  rw [← one_step,card_union_of_disjoint (disjoint_patch (arm_credit g 1).clear p.clear),
    ray_size]

theorem Crown.balance (h : Crown g e f w) (p : Inlay A k g (bud g e f w).cells)
    (l : OnBoard (A \ (outlet g).area) M) (t : Gauge) (lt : LinearPair t) :
    value (A ∪ head g) (charges [e,f,w]++M) t + t {2+35*(bud g e f w).nodes} +
      3*t {2} =
    value A ((tip g,35*(bud g e f w).nodes)::M) t + t {2} +
      contribution (A.card+35*(bud g e f w).nodes+loadSize M) (bud g e f w).nodes t +
      feesAt [e,f,w] t := by
  have s := p.step first_part
  have a : charges [e,f,w]=importsAt g (35*e.nodes) (35*f.nodes) (35*w.nodes) := by
    simp only [charges,importsAt,List.map_cons,List.map_nil,h.first,h.second,h.third]
  let j := (bud g e f w).nodes
  let H := A.card+35*j+loadSize M
  have n : j=1+e.nodes+f.nodes+w.nodes := rfl
  have y : H=A.card+35+loadSize M+(35*e.nodes+(35*f.nodes+35*w.nodes)) := by
    unfold H
    omega
  have q := s.read l _ _ _ _ y t lt
  rw [show 35+(35*e.nodes+(35*f.nodes+35*w.nodes))=35*j by omega,
    show 22+(35*e.nodes+(35*f.nodes+35*w.nodes))=35*j-13 by omega] at q
  have b : twin H (35*j) t=t {2+35*j}+t {2+A.card+loadSize M} := by
    rw [twin,lt,show 2+(H-35*j)=2+A.card+loadSize M by unfold H;omega]
  rw [a,swap_loads,q,contribution,b]
  simp only [H,j] at q ⊢
  simp only [feesAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

end Radial
end Hex.Honey
