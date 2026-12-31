import PortQueue
import SixGeometry

/-! The first three arms are attached by rotation and the next three by reflection. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
def threePorts (S : Finset Pt) (b : Bool) : List Opening :=
  [(S,b),(turn S,b),(turn (turn S),b)]

def sixPorts := threePorts outerPair true ++ threePorts (reflect outerPair) false

theorem rotate_credit {b : Bool} (a : BranchCredit S X b n) :
    BranchCredit (turn S) (turn X) b n := by
  have t := rho.chart.branch_map a
  rw [funext rho.action] at t
  have c : recolour (!tint rho.turn) b=b := by cases b <;> rfl
  rwa [c] at t

theorem turn_strip (h : turn A=A) (Y : Finset Pt) :
    turn (A \ Y)=A \ turn Y := by
  unfold turn at *
  rw [image_sdiff _ _ rho.injective,h]

theorem grow_three {b : Bool} {L : List Opening} {h d : ℕ}
    (a : MultiCredit A (threePorts S b ++ L) k h)
    (f : BranchCredit S X b n) (r : X.card=d) (v : turn A=A)
    (m : Apart (A \ S) X) (w : Apart X (turn X)) :
    MultiCredit (A ∪ orbit3 X) L (k+3*n) (h+3*d) := by
  change MultiCredit A ((S,b)::(turn S,b)::(turn (turn S),b)::L) k h at a
  have m₁ := rotate_apart m
  rw [turn_strip v] at m₁
  have m₂ := rotate_apart m₁
  rw [turn_strip v] at m₂
  have w₁ := rotate_apart w
  have w₂ := rotate_apart w₁
  rw [turn_three] at w₂
  have a₁ := a.attach f r m
  have a₂ := a₁.attach (rotate_credit f) ((turn_card _).trans r) (m₁.lift_sdiff w)
  have a₃ := a₂.attach (rotate_credit (rotate_credit f))
    ((turn_card _).trans ((turn_card _).trans r)) ((m₂.lift_sdiff w₂.symm).lift_sdiff w₁)
  rw [show k+3*n=k+n+n+n by omega, show h+3*d=h+d+d+d by omega,orbit3,
    ← union_assoc,← union_assoc]
  exact a₃

structure MirrorCentre (A : Finset Pt) : Prop where
  fee : MultiCredit A sixPorts 6 49
  rotation : turn A=A
  mirror : reflect A=A
  line : ∀ p ∈ A \ outerPair, p.1+p.2≤5

structure LongArm (X : Finset Pt) (n : ℕ) : Prop where
  fee : BranchCredit outerPair X true (4*n)
  size : X.card=35*n
  gap : inside X

theorem MirrorCentre.join (a : MirrorCentre A) (b : LongArm X n) :
    Optimal (dihedral A X) (6+24*n) := by
  have e : Apart (A \ outerPair) X := by
    intro p m q w f
    have := a.line _ m
    have := b.gap _ w
    have := gap f
    omega
  have p := grow_three (L:=threePorts (reflect outerPair) false) (b:=true) a.fee b.fee b.size a.rotation e b.gap.sep
  have i : turn (A ∪ orbit3 X)=A ∪ orbit3 X := by
    rw [turn_union,a.rotation,orbit_turn]
  have j := reflect_apart e
  have f : reflect (A \ outerPair)= A \ reflect outerPair := by
    unfold reflect
    rw [image_sdiff _ _ sigma.injective,show A.image sigma.map=A from a.mirror]
  rw [f] at j
  have m : BranchCredit (reflect outerPair) (reflect X) false (4*n) := by
    have u := sigma.chart.branch_map b.fee
    rw [funext sigma.action] at u
    exact u
  have px : MultiCredit (A ∪ orbit3 X) (threePorts (reflect outerPair) false ++ [])
      (6+3*(4*n)) (49+3*(35*n)) := by rw [List.append_nil];exact p
  have q := grow_three (L:=[]) (b:=false) px m ((reflect_card _).trans b.size) i
    (j.lift_sdiff b.gap.cross) b.gap.mirror_sep
  rw [show 6+3*(4*n)+3*(4*n)=6+24*n by omega] at q
  exact q.close (by omega) (by rw [(main_result.2.2 _ (by omega)).1];omega)

end Hex.Honey.ThreeArms
