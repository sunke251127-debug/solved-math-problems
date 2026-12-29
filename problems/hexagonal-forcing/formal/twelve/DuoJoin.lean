import DuoArm

/-! State-dependent charging at a common terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {A D S T X Y Z : Finset Pt} {b c : Bool} {k l m n : ℕ}
   {P Q : Patch} {U W : Finset V} {f : State}

structure PricedPivot (P : Patch) (U : Finset V) (b : Bool) (k l : ℕ) : Prop where
  core : PivotAt P U b 0
  cost : ∀ f, Legal P f → FreeAt P U b (price U b k l f) f

theorem PivotAt.priced (p : PivotAt P U b k) : PricedPivot P U b k k := by
  refine ⟨⟨p.perfect,p.live,p.same,p.reset,?_⟩,?_⟩
  · intro _ _ _ h
    omega
  intro f z
  simpa [price] using (show FreeAt P U b k f from p.cost f z)

theorem PricedPivot.fixed (p : PricedPivot P U b k k) : PivotAt P U b k := by
  refine ⟨p.core.perfect,p.core.live,p.core.same,p.core.reset,?_⟩
  intro f z
  have q := p.cost f z
  change FreeAt P U b k f
  simpa [price] using q

theorem OverlapAt.add_prices (a : OverlapAt P Q W) (z : Permits P W b)
    (i : W ⊆ U) (h : W.Nonempty) (y : PricedPivot Q U b k l)
    (x : ∀ f, Legal P f → HeldAt P W (price W b m n f) f) :
    PricedPivot (overlay P Q W) U b (m+k) (n+l) := by
  refine ⟨a.keep_pivot z y.core i ?_,?_⟩
  · intro _ _ _ r
    omega
  intro f g
  obtain ⟨u,v⟩ := a.legal.mp g
  have e := a.grow_at z i y.core.live g (x f u) (y.cost f v)
  rw [same_price y.core.same v i h] at e
  unfold price at *
  split <;> rename_i t <;> simpa [t] using e

/-- The extra conclusion can depend on the actual matching of the joined patch. -/
theorem PricedArm.attach (x : PricedArm S X b m n) (s : S ⊆ Z)
    (v : Z ⊆ A) (u : Apart (A \ S) X)
    (t : Flat A) (p : Q.C=areaOf A) (y : PricedPivot Q (verts Z) b k l)
    (R : Patch → Prop)
    (d : ∀ P, P.C=areaOf (S ∪ X) → OverlapAt P Q (verts S) → UniformOn P (verts S) →
      R (overlay P Q (verts S))) :
    Flat (A ∪ X) ∧ ∃ P : Patch, P.C=areaOf (A ∪ X) ∧
      PricedPivot P (verts Z) b (m+k) (n+l) ∧ R P := by
  have r := s.trans v
  have c := CommonDisk.meet x.one r u
  have w : CommonDisk (S ∪ X) A S := by
    refine ⟨c.flat,?_,?_,?_⟩ <;> rw [inter_comm]
    · exact c.cells
    · exact c.points
    exact c.sides
  have e : S ∪ X ∪ A=A ∪ X := by rw [union_comm _ A,← union_assoc,union_eq_left.mpr r]
  have f := w.join x.flat t
  rw [e] at f
  obtain ⟨P,q,o,j,g,a⟩ := x.witness
  have i := verts_mono s
  have h := w.overlap_at q p o y.core.perfect j.keeps
    (fun v n i' z w m => y.core.same v n i' (i z) w (i m))
  refine ⟨f,_,?_,h.add_prices j i x.present y a,d P q h g⟩
  rw [overlay_cells q p,e]

theorem SupportedPivot.charge_pair (a : SupportedPivot A Z b k)
    (x : PricedArm S X b l m) (y : PricedArm T Y b n (n+l-m))
    (s : S ⊆ Z) (t : T ⊆ Z)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (h : m≤n+l) (R : Patch → Prop)
    (d : ∀ P Q, P.C=areaOf (T ∪ Y) → OverlapAt P Q (verts T) → UniformOn P (verts T) →
      R (overlay P Q (verts T))) :
    Flat (A ∪ X ∪ Y) ∧ ∃ P : Patch, P.C=areaOf (A ∪ X ∪ Y) ∧
      PivotAt P (verts Z) b (n+(l+k)) ∧ R P := by
  have v' : Apart ((A ∪ X) \ T) Y := by
    apply (v.symm.add w.symm).symm.sub
    intro i hi
    obtain ⟨g,z⟩ := mem_sdiff.mp hi
    exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,z⟩))
  obtain ⟨P,p,b⟩ := a.witness
  obtain ⟨f,Q,q,c,_⟩ := x.attach s a.sub u a.flat p b.priced (fun _ => True) (by simp)
  obtain ⟨f',W,o,g,j⟩ := y.attach t (a.sub.trans subset_union_left) v' f q c R
    (fun P => d P Q)
  rw [show n+l-m+(m+k)=n+(l+k) by omega] at g
  exact ⟨f',W,o,g.fixed,j⟩

end Hex.Honey
