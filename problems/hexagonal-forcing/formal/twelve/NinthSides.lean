import PanelFit

/-! A side may be a leaf, or a hub with a leaf. Both have the same
interface with the centre, including the two clearance tests. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {S T W Z : Stock}
def FaceSide (j : D.Area) (t : D.Gate) (S : Stock) (X : Finset Pt) : Prop :=
  Apart (D.branchBody j t) X ∧
    ∀ ⦃c : Bool⦄ ⦃F : Chart c⦄ ⦃s : Seat⦄, D.Display j t F s →
      ∃ U ∈ S, X=(turned s U).toFinset.image F.f

def TwoSides (j : D.Area) (t u : D.Gate) (S T : Stock) : Prop :=
  ∃ X Y, D.A=D.clip j ∪ X ∪ Y ∧ D.FaceSide j t S X ∧ D.FaceSide j u T Y ∧ Apart X Y

theorem leaf_side (a : D.Trim t) (x : D.JoinAt j i t) (d : D.BranchList i t W)
    (v : TailList W S) : D.FaceSide j t S (D.wing j i t) :=
  ⟨D.wing_far x.sep x.near x.parent,fun _ _ _ p => D.wing_in_frame a x p d v⟩

theorem twin_leaves (x : D.JoinAt j i t) (y : D.JoinAt j r u) (ne : t≠u)
    (e : D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u)
    (m : D.FaceSide j t S (D.wing j i t)) (n : D.FaceSide j u T (D.wing j r u)) :
    D.TwoSides j t u S T := ⟨_,_,e,m,n,D.wings_apart j x.own y.own ne⟩

namespace TwoSides
variable {D} (a : D.TwoSides j t u S T)
include a

theorem swap : D.TwoSides j u t T S := by
  obtain ⟨X,Y,g,m,n,b⟩ := a
  exact ⟨Y,X,g.trans (union_right_comm _ _ _),n,m,b.symm⟩

theorem locate {H : List Pt} {c : Bool} {F : Chart c} {s v : Seat}
    (e : D.clip j=H.toFinset.image F.f) (p : D.Display j t F s)
    (q : D.Display j u F v) (f : JoinsAt Z H s v S T) : Within Z D.A := by
  obtain ⟨A,B,g,⟨o,l⟩,⟨a,r⟩,apart⟩ := a
  obtain ⟨X,m,z⟩ := l p
  obtain ⟨Y,n,h⟩ := r q
  have dx : Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← p.2,← z]
    exact o
  have dy : Apart (H.toFinset \ (Seat.cap v).toFinset) (turned v Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← q.2,← h]
    exact a
  rw [z,h] at apart
  obtain ⟨C,k,y⟩ := f _ m dx _ n dy (Apart.back F apart)
  exact ⟨C,k,y.trans ⟨c,F,by rw [g,e,z,h,image_union,image_union]⟩⟩

end TwoSides

end Hex.Honey.World
