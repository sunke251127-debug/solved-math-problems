import SixJoin

/-! The same 35-cell block gives a long arm in any one of the six sectors. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
def raised (X : Finset Pt) := ∀ p ∈ X, 3≤p.2

theorem lifted_arm (b : Branch X n 0) (r : raised X) : LongArm (liftTo X) n := by
  constructor
  · have w := liftPose.chart.branch_map b.fee
    rw [funext liftPose.action,Nat.add_zero] at w
    exact w
  · rw [liftTo,card_image_of_injective _ liftPose.injective,b.span]
    omega
  intro p m
  obtain ⟨y,t,rfl⟩ := mem_image.mp m
  have := r y t
  have := b.near y t
  rw [lift_map]
  change 2≤y.2 ∧ 2≤y.1+3 ∧ 7≤y.2+(y.1+3)
  omega

theorem Block.raised_arms (w : Block X v) (e : Branch X 1 0)
    (r : raised X) (p : 1≤n) : ∃ Y, Branch Y n 0 ∧ raised Y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨X,e,r⟩
    obtain ⟨Z,z,g⟩ := ih (by omega)
    refine ⟨_,w.attach z,?_⟩
    intro y m
    rcases mem_union.mp m with l|l
    · exact r y l
    obtain ⟨q,a,rfl⟩ := mem_image.mp l
    have := w.up.2
    have := g q a
    change 3≤v.2+q.2
    omega

theorem MirrorCentre.realize (a : MirrorCentre A) (w : Block X v)
    (e : Branch X 1 0) (r : raised X) (p : 1≤n) :
    ∃ B, Optimal B (6+24*n) ∧ Threefold B ∧ ParityMotion true B B := by
  obtain ⟨Y,y,z⟩ := w.raised_arms e r p
  exact ⟨_,a.join (lifted_arm y z),dihedral_symmetry a.rotation a.mirror⟩

end Hex.Honey.ThreeArms
