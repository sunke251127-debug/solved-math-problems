import JoinRenewal
import SixthExclude

/-! Three disjoint sectors of the triangular lattice. The inequalities
leave a full lattice gap between successive rotated branches. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
abbrev rho : Pose := ⟨(0,0),2,false⟩
def turn (X : Finset Pt) := X.image rho.map
def port : Finset Pt := {(1,2),(2,1)}
def rise (v : Pt) (X : Finset Pt) := X.image (fun p => v+p)

def confined (X : Finset Pt) := ∀ p ∈ X, -1≤p.1 ∧ -1≤p.2 ∧ 4≤p.1+p.2

theorem rotate (p : Pt) : rho.map p=(-p.1-p.2,p.1) := by
  simp [Pose.map,Chart.rot]

theorem turn_three (A : Finset Pt) : turn (turn (turn A))=A := by
  unfold turn
  rw [image_image,image_image]
  have h : (rho.map ∘ rho.map) ∘ rho.map=id :=
    funext ((show Triangular rho from ⟨rfl,.inl rfl⟩).cycles)
  rw [h,image_id]

theorem turn_union (A B : Finset Pt) : turn (A ∪ B)=turn A ∪ turn B := image_union A B

theorem turn_card (A : Finset Pt) : (turn A).card=A.card :=
  card_image_of_injective _ rho.injective

theorem turn_branch (p : BranchCredit S X true n) :
    BranchCredit (turn S) (turn X) true n := by
  have h := rho.chart.branch_map p
  rw [funext rho.action] at h
  exact h

theorem rise_branch (v : Pt) (p : BranchCredit S X true n) :
    BranchCredit (rise v S) (rise v X) true n := by
  let F : Chart false := Chart.base v 0 (by decide)
  exact F.branch_map p

theorem gap (e : p=q ∨ Adj p q) : q.1≤p.1+1 ∧ q.2≤p.2+1 ∧
    q.1+q.2≤p.1+p.2+1 := by
  rcases e with rfl|⟨i,rfl⟩
  · omega
  have d := (by decide : ∀ j : I, (dir j).1≤1 ∧ (dir j).2≤1 ∧
    (dir j).1+(dir j).2≤1) i
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem rotate_apart (h : Apart S X) : Apart (turn S) (turn X) := by
  intro x m y n d
  obtain ⟨a,b,rfl⟩ := mem_image.mp m
  obtain ⟨p,q,rfl⟩ := mem_image.mp n
  apply h _ b _ q
  rcases d with d|d
  · exact Or.inl (rho.injective d)
  rw [← rho.action,← rho.action] at d
  exact Or.inr (rho.chart.reflect d)

theorem first_gap (x : confined X) (y : confined Y) : Apart (turn X) Y := by
  intro p a q b e
  obtain ⟨u,m,rfl⟩ := mem_image.mp a
  have k := (gap e).1
  rw [rotate] at k
  change q.1≤-u.1-u.2+1 at k
  have h := x _ m
  have j := y _ b
  omega

theorem outside (a : ∀ p ∈ A, p.1+p.2≤2) (x : confined X) : Apart A X := by
  intro p b q c e
  have := a _ b
  have := x _ c
  have := gap e
  omega

end Hex.Honey.ThreeArms
