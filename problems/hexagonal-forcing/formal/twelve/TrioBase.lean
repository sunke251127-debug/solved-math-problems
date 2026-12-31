import FourReady

/-! Three independent openings at the centre may have different colours and carry different costs. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Grow
variable {A S T U X Y Z : Finset Pt} {k l m n : ℕ} {a b c : Bool}

structure ThreeSite (A S T U : Finset Pt) (a b c : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  two : Flat T
  three : Flat U
  lsub : S ⊆ A
  msub : T ⊆ A
  rsub : U ⊆ A
  lm : Apart S T
  lr : Apart S U
  mr : Apart T U
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    Held P (verts S) ∧ Held P (verts T) ∧ Held P (verts U) ∧
    Permits P (verts S) a ∧ Permits P (verts T) b ∧ Permits P (verts U) c ∧
    FixedCost P (verts S ∪ (verts T ∪ verts U)) k

theorem ThreeSite.first (v : ThreeSite A S T U a b c k) (x : Limb S X a l)
    (f : Apart (A \ S) X) : Central (A ∪ X) T U b c (k+l) := by
  obtain ⟨P,p,pf,h1,h2,h3,z1,z2,z3,cost⟩ := v.witness
  obtain ⟨Q,q,qf,s1,c1⟩ := x.witness
  have j := CommonDisk.meet v.one v.lsub f
  have eq : A ∪ (S ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr v.lsub]
  have flat := j.join v.flat x.flat
  rw [eq] at flat
  have o := j.overlap_at p q pf qf h1 s1
  have d {W : Finset Pt} (e : W ⊆ A) (u) (m : u ∈ verts W) : Live P.C u := by
    rw [p,← live_repr]
    exact verts_mono e m
  have oe := overlay_cells (U:=verts S) p q
  rw [eq] at oe
  refine ⟨flat,v.two,v.three,v.msub.trans subset_union_left,v.rsub.trans subset_union_left,
    v.mr,_,oe,o.perfect,o.hold_next h2 (d v.msub) v.lm.vertices,
    o.hold_next h3 (d v.rsub) v.lr.vertices,o.permit_next z2 (d v.msub) v.lm.vertices,
    o.permit_next z3 (d v.rsub) v.lr.vertices,?_⟩
  apply o.add z1 cost c1 _ (disjoint_union_right.mpr ⟨v.lm.vertices,v.lr.vertices⟩)
  intro u m
  exact (mem_union.mp m).elim (d v.msub u) (d v.rsub u)

theorem ThreeSite.join (v : ThreeSite A S T U a b c k)
    (x : Limb S X a l) (y : Limb T Y b m) (z : Limb U Z c n)
    (fx : Apart (A \ S) X) (fy : Apart (A \ T) Y) (fz : Apart (A \ U) Z)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z)
    (pos : 1≤k+l+m+n) (total : A.card+X.card+Y.card+Z.card=H (k+l+m+n)) :
    Optimal (A ∪ X ∪ Y ∪ Z) (k+l+m+n) := by
  apply (v.first x fx).fork y z (left_more fy xy) (left_more fz xz) yz pos
  rwa [card_union_of_disjoint (disjoint_patch x.clear fx)]

end Hex.Honey
