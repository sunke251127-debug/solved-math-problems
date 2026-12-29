import AnchorEight
import OpenCenter
import FourFloors
import SmallResult

/-! Read an open socket from a centre certificate. Assemble the two 35-cell arms and recover the center in every congruent image. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T X Y : Finset Pt} {b c : Bool} {k l m : ℕ}
  {P Q R : Patch} {U W : Finset V}


namespace QuotientData
open Frontier
variable {h n d : ℕ} {L K : List Pt} {Z : QuotientData h n m d}
    {G : Matrix m} {hop : Fin m → Fin m → Fin d} {i : Fin m}

theorem CenterTable.solid_on (z : Z.CenterTable L G hop) (a : Z.Socket K.toFinset i) :
    SolidOn L.toFinset K.toFinset := by
  refine ⟨_,Z.toLayout.exact_cells z.layout,Z.toMesh.physical z.good.valid,?_⟩
  intro f e x r y t
  obtain ⟨g,_,l⟩ := Z.read z.good f e
  rw [l x (a.sub x r),l y (a.sub y t),(a.mark _ (a.sub x r)).mp r,(a.mark _ (a.sub y t)).mp t]

end QuotientData

theorem Credit.anchor8 (a : Credit A S T b c 4) (x : BranchCredit S X b 4)
    (y : BranchCredit T Y c 4) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (h : Apart X Y) (L : SolidOn A S) (J : SolidOn A T)
    (g : Optimal A 4) (l : X.card=35) (r : Y.card=35) : Anchor8 (A ∪ X ∪ Y) A := by
  have d : Optimal (A ∪ X ∪ Y) 12 :=
    a.fork x y u v h (by decide) (by rw [l,r,g.2.2.2,formula,formula];decide)
  obtain ⟨P,Q,p,p',q,q',o⟩ := a.open_pair x y u v h L J
  exact World.anchor g d u v h a.separate (disjoint_patch x.clear u)
    (disjoint_patch y.clear v) l r p p' q q' o

end Hex.Honey
