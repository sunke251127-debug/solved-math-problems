import ArmGrow

/-! Join three rotated copies. The geometry of the centre and the
separating inequalities certify every number of extension steps. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
def flower (A X : Finset Pt) := A ∪ X ∪ turn X ∪ turn (turn X)

structure Centre (A : Finset Pt) : Prop where
  fee : ThreeCredit A port (turn port) (turn (turn port)) 3
  size : A.card=22
  rotation : turn A=A
  start : ∀ p ∈ A \ port, p.1+p.2≤2

theorem Centre.rotates (a : Centre A) (X) : Threefold (flower A X) := by
  refine ⟨rho,⟨rfl,.inl rfl⟩,?_⟩
  change flower A X=turn (flower A X)
  rw [flower,turn_union,turn_union,turn_union,turn_three,a.rotation]
  ac_rfl

theorem Centre.flower_optimal (a : Centre A) {r : ℕ} (h : r≤1) (b : Branch X n r) :
    Optimal (flower A X) (3+12*n+3*r) := by
  let m := 4*n+r
  have sx := outside a.start b.near
  have ty := rotate_apart sx
  have w (U) : turn (A \ U)=A \ turn U := by
    unfold turn
    rw [image_sdiff _ _ rho.injective,show A.image rho.map=A from a.rotation]
  rw [w] at ty
  have uz := rotate_apart ty
  rw [w] at uz
  have xy := (first_gap b.near b.near).symm
  have yz := rotate_apart xy
  have xz := (rotate_apart yz).symm
  rw [turn_three] at xz
  have e : 3+12*n+3*r=3+m+m+m := by unfold m;omega
  rw [e]
  apply a.fee.fork b.fee (turn_branch b.fee) (turn_branch (turn_branch b.fee))
    sx ty uz xy xz yz (by omega)
  rw [a.size,turn_card,turn_card,turn_card,b.span,(main_result.2.2 _ (by omega)).1]
  omega

theorem Centre.realizes (a : Centre A) (base : Block Y v) {r : ℕ}
    (start : Branch Z 1 r) (p : 1≤n) (h : r≤1) :
    ∃ B, Optimal B (3+12*n+3*r) ∧ Threefold B := by
  obtain ⟨X,b⟩ := base.branches start p
  exact ⟨_,a.flower_optimal h b,a.rotates _⟩

end Hex.Honey.ThreeArms
