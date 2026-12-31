import NonaTransport
import NonaBlock

/-! Pin budgets for two branches with a common terminal.
Both branches may touch the same cell or vertex of the terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {A D S T X Y Z : Finset Pt} {b : Bool} {k l m : ℕ}

structure SupportedPivot (A Z : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  flat : Flat A
  sub : Z ⊆ A
  witness : ∃ P : Patch, P.C=areaOf A ∧ PivotAt P (verts Z) b k

theorem SupportedPivot.add (a : SupportedPivot A Z b k) (x : LockedArm S X b l)
    (s : S ⊆ Z) (u : Apart (A \ S) X) : SupportedPivot (A ∪ X) Z b (l+k) := by
  have r := s.trans a.sub
  have c := CommonDisk.meet x.pin.one r u
  have d : CommonDisk (S ∪ X) A S := by
    refine ⟨c.flat,?_,?_,?_⟩ <;> rw [inter_comm]
    · exact c.cells
    · exact c.points
    exact c.sides
  have eq1 : S ∪ X ∪ A=A ∪ X := by rw [union_comm _ A,← union_assoc,union_eq_left.mpr r]
  have f := d.join x.pin.flat a.flat
  rw [eq1] at f
  obtain ⟨P,p,pf,h,z,lw⟩ := x.pin.witness
  obtain ⟨Q,q,j⟩ := a.witness
  have g := verts_mono s
  have y := d.overlap_at p q pf j.perfect h
    (fun v n i t w m => j.same v n i (g t) w (g m))
  refine ⟨f,a.sub.trans subset_union_left,_,?_,y.grow_pivot z lw j g⟩
  rw [overlay_cells p q,eq1]

theorem SupportedPivot.triple (a : SupportedPivot A Z true k)
    (h : 3≤k) (c : A.card=H k) (s : Z.card=6) :
    Optimal A k ∧ HasTriple A := by
  obtain ⟨⟨P,M⟩,p,f⟩ := a.witness
  change P=areaOf A at p
  subst P
  let D : World := ⟨A,M,a.flat,f.perfect⟩
  have u := needed_optimum (by omega : 1≤k) c a.flat rfl f.perfect f.need
  obtain ⟨t,m,_⟩ := World.pivot_triple (D:=D) u h a.sub s f
  exact ⟨u,D,rfl,t,m⟩

theorem SupportedPivot.join_two (a : SupportedPivot A Z true k)
    (x : LockedArm S X true l) (y : LockedArm T Y true m) (s : S ⊆ Z) (t : T ⊆ Z)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (hk : 3≤m+(l+k)) (c : A.card+X.card+Y.card=H (m+(l+k))) (d : Z.card=6) :
    Optimal (A ∪ X ∪ Y) (m+(l+k)) ∧ HasTriple (A ∪ X ∪ Y) := by
  have v' : Apart ((A ∪ X) \ T) Y := by
    apply (v.symm.add w.symm).symm.sub
    intro i hi
    obtain ⟨g,n⟩ := mem_sdiff.mp hi
    exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,n⟩))
  refine ((a.add x s u).add y t v').triple hk ?_ d
  have ax := disjoint_patch x.clear u
  have ay := disjoint_patch y.clear v
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,w.disj⟩),
    card_union_of_disjoint ax,c]

end Hex.Honey
