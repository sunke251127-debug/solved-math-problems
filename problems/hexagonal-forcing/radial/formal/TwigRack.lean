import RadialRun

/-! A block with one protected inlet and a finite list of open outlets. Closing an outlet leaves the other credits intact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
variable {S X Y A B : Finset Pt} {x : Plug} {L : List Plug} {k l : ℕ}
structure Rack (S X : Finset Pt) (L : List Plug) (k : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  site : ∀ p ∈ L, Flat p.area ∧ p.area ⊆ X
  witness : ∃ (P : Patch) (W : Finset V), P.C=areaOf (S ∪ X) ∧
    Perfect P ∧ verts S ⊆ W ∧ (∀ v ∈ W, Live P.C v) ∧
    Disjoint (locked L) W ∧ UniformOn P W ∧ Permits P W true ∧
    (∀ p ∈ L, Held P (verts p.area) ∧ Permits P (verts p.area) p.bit) ∧
    ∀ f, Legal P f → HeldAt P (locked L ∪ W) (k-owed f L) f

theorem Rack.close (a : Rack S X [] k) : BranchCredit S X true k := by
  obtain ⟨P,W,p,pf,e,s,_,u,m,_,c⟩ := a.witness
  refine ⟨a.flat,a.clear,P,p,pf,?_,release_end e (fun _ h => s _ (e h)) m ?_⟩
  · exact fun f h i j v w => u f h i (e j) v (e w)
  simpa only [locked,empty_union,owed,Nat.sub_zero] using c

theorem Rack.add (a : Rack S X (x::L) k) (b : BranchCredit x.area Y x.bit l)
    (gap : Apart ((S ∪ X) \ x.area) Y) (far : ∀ y ∈ L, Apart x.area y.area) :
    Rack S (X ∪ Y) L (k+l) := by
  obtain ⟨P,W,p,pf,e,s,d,u,m,mark,cost⟩ := a.witness
  obtain ⟨Q,q,qf,uniform,free⟩ := b.witness
  obtain ⟨keep,relax⟩ := mark x List.mem_cons_self
  obtain ⟨flat,cov⟩ := a.site x List.mem_cons_self
  have sub : x.area ⊆ S ∪ X := cov.trans subset_union_right
  have meet := CommonDisk.meet flat sub gap
  have eq : S ∪ X ∪ (x.area ∪ Y)=S ∪ (X ∪ Y) := by
    rw [← union_assoc (S ∪ X),union_eq_left.mpr sub,union_assoc]
  have c := meet.join a.flat b.flat
  rw [eq] at c
  have ov := meet.overlap_at p q pf qf keep uniform
  have oe := overlay_cells (U:=verts x.area) p q
  rw [eq] at oe
  have site (y) (h : y ∈ L) := a.site _ (List.mem_cons_of_mem _ h)
  have aux (y) (h : y ∈ L) (v) (n : v ∈ verts y.area) : Live P.C v := by
    rw [p,← live_repr]
    exact verts_mono ((site y h).2.trans subset_union_right) n
  rw [locked,disjoint_union_left] at d
  have clearY : Disjoint S Y := (disjoint_patch b.clear gap).mono_left subset_union_left
  refine ⟨c,disjoint_union_right.mpr ⟨a.clear,clearY⟩,
    fun y h => ⟨(site _ h).1,(site _ h).2.trans subset_union_left⟩,
    _,W,oe,ov.perfect,e,fun v h => live_union.mpr (.inl (s v h)),d.2,?_,
    ov.permit_next m s d.1,?_,?_⟩
  · exact fun f h => u f (ov.legal.mp h).1
  · intro y h
    obtain ⟨t,r⟩ := mark _ (List.mem_cons_of_mem _ h)
    exact ⟨ov.hold_next t (aux y h) (far _ h).vertices,
      ov.permit_next r (aux y h) (far _ h).vertices⟩
  have live : ∀ v ∈ locked L ∪ W, Live P.C v := by
    intro v h
    rcases mem_union.mp h with t|t
    · obtain ⟨y,f,z⟩ := locked_iff.mp t
      exact aux _ f _ z
    exact s _ t
  have dis : Disjoint (verts x.area) (locked L ∪ W) := by
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,d.1⟩
    intro v w h
    obtain ⟨y,t,r⟩ := locked_iff.mp h
    exact disjoint_left.mp (far _ t).vertices w r
  intro f h R small
  obtain ⟨i,j⟩ := ov.legal.mp h
  have charge := cost f i
  rw [locked,owed,union_assoc] at charge
  exact ov.add_at h relax charge (free f j) live dis R (by omega)

end Radial
end Hex.Honey
