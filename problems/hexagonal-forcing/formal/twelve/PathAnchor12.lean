import SidePair12
import CentreCode
import PathCriterion
import NoNest

/-! An optimal central tile can be recovered independently of the matching. Only the two path classes can have this 22-cell centre with exactly two shared ports. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}


open World

def PathClass (A : Finset Pt) :=
  Class12 .path6 A ∨ Class12 .end8 A

theorem PathClass.optimal (p : PathClass A) : Optimal A 12 := p.elim And.left And.left

def PathAnchor (A B : Finset Pt) := PathClass A ∧ BalancedClip A B

theorem PathAnchor.move {F : Chart c}
    (p : PathAnchor A B) (q : PathAnchor X Y) (e : X=A.image F.f) : Y=B.image F.f :=
  p.2.move q.2 e

theorem Credit.path_anchor (a : Credit A S T b c 3) (x : BranchCredit S X b 4)
    (y : BranchCredit T Y c 5) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (h : Apart X Y) (s : SafePort A S) (t : SafePort A T) (L : SolidOn A S) (J : SolidOn A T)
    (g : Optimal A 3) (l : X.card=35) (r : Y.card=44) : PathAnchor (A ∪ X ∪ Y) A := by
  have z : Optimal (A ∪ X ∪ Y) 12 :=
    a.fork x y u v h (by decide) (by rw [l,r,g.2.2.2,formula,formula];decide)
  obtain ⟨⟨p₀,M⟩,⟨q₀,N⟩,p,m,q,n,o⟩ := a.open_pair x y u v h L J
  change p₀=areaOf A at p
  change q₀=areaOf (A ∪ X ∪ Y) at q
  subst p₀ q₀
  let E : World := ⟨A,M,flat_iff_holeFree.mpr g.1,m⟩
  let D : World := ⟨A ∪ X ∪ Y,N,flat_iff_holeFree.mpr z.1,n⟩
  obtain ⟨i,f⟩ := World.three_is_clip (n:=2) (D:=D) (E:=E) (by decide) z g o
  change D.clip i=A at f
  have d := D.two_seat_degree z (show D.A=D.clip i ∪ X ∪ Y by rw [f])
    (S:=S) (T:=T) (by rw [f];exact u) (by rw [f];exact v) h a.separate s.tight t.tight
    (by rw [f];exact disjoint_patch x.clear u) (by rw [f];exact disjoint_patch y.clear v) l r
  exact ⟨D.path_of_two z (by rw [f,g.2.2.2,formula];decide) d,
    a.buffer x y u v h s t l r (z.2.2.2.trans (by rw [formula];decide)),D,rfl,i,f⟩

end Hex.Honey
