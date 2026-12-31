import HarborSeparate
import HarborMouth

/-! A rooted substitution theorem for directed volumes. A common suffix preserves both histogram equality and the obstruction to relabelling the area tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

structure Twins (A B X : Finset Pt) (o p : Pt) : Prop where
  first : Mouth A X o p
  second : Mouth B X o p
  equal : A.card=B.card
  test : ∀ f, entry A o f=entry B o f
  differs : counter A≠counter B

theorem Twins.base (t : Twins A B X o p) (hk : 3≤k) (a : Optimal A k) (b : Optimal B k) :
    Collision A B k := by
  apply distinct hk a b _ t.differs
  intro m
  rw [t.first.root,t.second.root,t.test]

theorem Twins.replace (t : Twins A B X o p)
    (s : Bridge A K X Y o p R) (u : Bridge B K X Y o p R)
    (hk : 3≤k) (a : Optimal (A ∪ K) k) (b : Optimal (B ∪ K) k) :
    Collision (A ∪ K) (B ∪ K) k := by
  apply distinct hk a b
  · intro m
    have z : hit m=(fun n _ => hit m n true) := rfl
    have h := s.dock.two s.good (fun n => hit m n true)
    have j := u.dock.two u.good (fun n => hit m n true)
    rw [← z] at h j
    rw [s.good.single s.rim s.start,u.good.single u.rim u.start,h,j,
      s.mouth t.first,u.mouth t.second,t.equal,t.test]
  rw [s.dock.count s.good s.rim s.start t.first.good t.first.window
    t.first.start s.matchCap,u.dock.count u.good u.rim u.start t.second.good t.second.window
    t.second.start u.matchCap]
  exact fun v => t.differs (Nat.add_right_cancel v)

end Harbors

end Hex.Honey
