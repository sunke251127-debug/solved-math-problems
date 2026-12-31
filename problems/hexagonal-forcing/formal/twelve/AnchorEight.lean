import WindowRoot
import WindowExit

/-! Intrinsic recognition of the 31-cell central tile. It is fixed once the outer shape and its lattice orientation are given. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T X Y : Finset Pt} {b c : Bool} {k l m : ℕ}
  {P Q R : Patch} {U W : Finset V}


open World

def Anchor8 (A B : Finset Pt) : Prop :=
  Optimal A 12 ∧ ∃ D : World, D.A=A ∧ ∃ i, D.Tree12 i .middle8 ∧ D.clip i=B

theorem Anchor8.classify (g : Anchor8 A B) : Class12 .middle8 A := by
  obtain ⟨a,D,e,i,u,_⟩ := g
  exact ⟨a,D,e,i,u⟩

theorem Anchor8.move {F : Chart c}
    (g : Anchor8 A B) (h : Anchor8 X Y) (f : X=A.image F.f) : Y=B.image F.f := by
  obtain ⟨a,D,rfl,i,u,rfl⟩ := g
  obtain ⟨b,E,rfl,j,v,rfl⟩ := h
  obtain ⟨l,t⟩ := place_area (D:=D) (E:=E) f i
  have w := (Tree12.unique b (place_tree12 f a b t u) v).1
  subst l
  exact place_clip_eq f t

theorem World.anchor (a : Optimal A 4) (d : Optimal (A ∪ X ∪ Y) 12)
    (f : Apart (A \ S) X) (g : Apart (A \ T) Y) (h : Apart X Y) (j : Apart S T)
    (u : Disjoint A X) (v : Disjoint A Y)
    (l : X.card=35) (r : Y.card=35) (p : P.C=areaOf A) (p' : Perfect P)
    (q : Q.C=areaOf (A ∪ X ∪ Y)) (q' : Perfect Q) (o : StateWindow P Q) :
    Anchor8 (A ∪ X ∪ Y) A := by
  rcases P with ⟨p₀,M⟩
  rcases Q with ⟨q₀,N⟩
  change p₀=areaOf A at p
  change q₀=areaOf (A ∪ X ∪ Y) at q
  subst p₀ q₀
  let E : World := ⟨A,M,flat_iff_holeFree.mpr a.1,p'⟩
  let D : World := ⟨A ∪ X ∪ Y,N,flat_iff_holeFree.mpr d.1,q'⟩
  obtain ⟨i,t,x,e⟩ := D.window_root (n:=2) (E:=E) (by decide) d a o
  change A=D.clip i at e
  have n := D.two_exits d (show D.A=D.clip i ∪ X ∪ Y by rw [← e])
    (S:=S) (T:=T) (by rw [← e];exact f) (by rw [← e];exact g) h j
    (e ▸ u) (e ▸ v) l r
  have b := D.root_degrees (n:=2) (by decide) d t
  dsimp only at b
  obtain ⟨s,w⟩ := D.tree_of_twelve d t
  have code : s=.middle8 := Kind12.separates (w.code.trans (by
    rw [x,show (D.joint i).card=2 by omega];rfl))
  exact ⟨d,D,rfl,i,code ▸ w,e.symm⟩

end Hex.Honey
