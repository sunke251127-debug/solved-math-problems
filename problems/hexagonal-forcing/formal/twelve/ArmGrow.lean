import ArmSector

/-! Extension of one arm along x+y. The two overlapping cells lie at
height three in the new coordinates, leaving every other cell strictly below. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
structure Block (X : Finset Pt) (v : Pt) : Prop where
  fee : Renewal port X (rise v port) 4
  span : X.card=35
  near : confined X
  up : 0≤v.1 ∧ 0≤v.2
  top : ∀ p ∈ (port ∪ X) \ rise v port, p.1+p.2≤v.1+v.2+2

structure Branch (X : Finset Pt) (n r : ℕ) : Prop where
  fee : BranchCredit port X true (4*n+r)
  span : X.card=35*n+9*r
  near : confined X

theorem Block.attach {r : ℕ} (a : Block X v) (b : Branch Y n r) :
    Branch (X ∪ rise v Y) (n+1) r := by
  have sep : Apart ((port ∪ X) \ rise v port) (rise v Y) := by
    intro p m q l t
    obtain ⟨u,z,rfl⟩ := mem_image.mp l
    have e := a.top _ m
    have g := b.near _ z
    have f := (gap t).2.2
    simp only [Prod.fst_add,Prod.snd_add] at f
    omega
  have d := rise_branch v b.fee
  refine ⟨?_,?_,?_⟩
  · rw [show 4*(n+1)+r=4+(4*n+r) by omega]
    exact a.fee.join d sep
  · have u : Disjoint X (rise v Y) := (disjoint_patch d.clear sep).mono_left subset_union_right
    have w : (rise v Y).card=Y.card := card_image_of_injective _ (fun _ _ e => add_left_cancel e)
    rw [card_union_of_disjoint u,a.span,w,b.span]
    omega
  intro p m
  rcases mem_union.mp m with m|m
  · exact a.near _ m
  obtain ⟨u,z,rfl⟩ := mem_image.mp m
  have h := b.near _ z
  have d := a.up
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem Block.branches {r : ℕ} (a : Block X v) (b : Branch Y 1 r)
    (p : 1≤n) : ∃ Z, Branch Z n r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨Y,b⟩
    obtain ⟨Z,z⟩ := ih (by omega)
    exact ⟨_,a.attach z⟩

end Hex.Honey.ThreeArms
