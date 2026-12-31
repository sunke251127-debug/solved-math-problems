import ForkWindow

/-! The assembled system is an order-twelve fork. Recover the trivalent clip and transport it across arbitrary lattice isometries. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}


open World

def ForkAnchor (A B : Finset Pt) : Prop :=
  Optimal A 12 ∧ ∃ D : World, D.A=A ∧ ∃ i, D.Tree12 i .fork6 ∧ D.clip i=B

theorem ForkAnchor.classify (g : ForkAnchor A B) : Class12 .fork6 A := by
  obtain ⟨a,D,e,i,u,_⟩ := g
  exact ⟨a,D,e,i,u⟩

theorem ForkAnchor.move {F : Chart c}
    (g : ForkAnchor A B) (h : ForkAnchor X Y) (f : X=A.image F.f) : Y=B.image F.f := by
  obtain ⟨a,D,rfl,i,u,rfl⟩ := g
  obtain ⟨q,E,rfl,j,v,rfl⟩ := h
  obtain ⟨l,t⟩ := place_area (D:=D) (E:=E) f i
  have w := (Tree12.unique q (place_tree12 f a q t u) v).1
  subst l
  exact place_clip_eq f t

theorem ForkPriceCore.anchor (a : ForkPriceCore A S T U b c d)
    (w : BranchCredit S W b 4) (x : Limb T X c 3) (y : Limb U Y d 3)
    (r : Apart (A \ S) W) (h : Apart (A \ T) X) (v : Apart (A \ U) Y)
    (l : Apart W X) (k : Apart W Y) (t : Apart X Y)
    (I : SolidOn A S) (L : SolidOn A T) (J : SolidOn A U)
    (o : Optimal A 3) (n : W.card=35) (e : X.card=22) (f : Y.card=22) :
    ForkAnchor (A ∪ W ∪ X ∪ Y) A := by
  obtain ⟨q,⟨p₀,M⟩,⟨q₀,N⟩,p,p',g,g',win⟩ := a.real w x y r h v l k t I L J o n e f
  change p₀=areaOf A at p
  change q₀=areaOf (A ∪ W ∪ X ∪ Y) at g
  subst p₀ q₀
  let E : World := ⟨A,M,flat_iff_holeFree.mpr o.1,p'⟩
  let D : World := ⟨A ∪ W ∪ X ∪ Y,N,flat_iff_holeFree.mpr q.1,g'⟩
  obtain ⟨i,s⟩ := World.three_is_clip (n:=2) (D:=D) (E:=E) (by decide) q o win
  change D.clip i=A at s
  refine ⟨q,D,rfl,i,?_,s⟩
  exact D.fork_exits (i:=i) q (show D.A=D.clip i ∪ W ∪ X ∪ Y by rw [s])
    (by rw [s,o.2.2.2,formula];decide) (S:=S) (T:=T) (U:=U)
    (by rw [s];exact r) (by rw [s];exact h) (by rw [s];exact v)
    l k t a.sw a.se a.we
    (by rw [s];exact disjoint_patch w.clear r) (by rw [s];exact disjoint_patch x.clear h)
    (by rw [s];exact disjoint_patch y.clear v) n e f

end Hex.Honey
