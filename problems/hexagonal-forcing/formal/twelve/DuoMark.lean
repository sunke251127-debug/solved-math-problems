import DuoJoin

/-! Four varying cells and two externally resettable ends suffice
to identify a branch after an arbitrary compatible attachment. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {A S X Y : Finset Pt} {b c : Bool} {p : Pt}
   {P Q : Patch} {U : Finset V}

def Varies (P : Patch) (p : Pt) :=
  P.C p ∧ ∃ f, Legal P f ∧
    ∃ v ∈ corners p, ∃ w ∈ corners p, f v ≠ f w

def Spoke (P : Patch) (p : Pt) (X : Finset Pt) :=
  ∃ y, Adj p y ∧ Varies P y ∧ ∃ x ∈ X, Adj y x

structure SideEnd (P : Patch) (X : Finset Pt) (b : Bool) : Prop where
  size : X.card=4
  sub : ∀ p ∈ X, P.C p
  same : UniformOn P (verts X)
  reset : Permits P (verts X) b

def BranchMark (P : Patch) (S : Finset Pt) (b : Bool) :=
  ∃ (X Y : Finset Pt) (p : Pt), SideEnd P X b ∧ SideEnd P Y b ∧
    Disjoint (verts S) (verts X) ∧ Disjoint (verts S) (verts Y) ∧
    Disjoint (verts X) (verts Y) ∧ Varies P p ∧
    Spoke P p S ∧ Spoke P p X ∧ Spoke P p Y

def MarkedExtension (S A : Finset Pt) (b : Bool) :=
  ∀ P : Patch, P.C=areaOf (S ∪ A) → Perfect P → BranchMark P S b

namespace OverlapAt
variable (a : OverlapAt P Q U)
include a

theorem extend_state (h : UniformOn P U) (f) (m : Legal P f) :
    ∃ g, Legal (overlay P Q U) g ∧ ∀ v, Live P.C v → g v=f v := by
  obtain ⟨b,u⟩ : ∃ b, ∀ v ∈ U, f v=b := by
    by_cases e : U.Nonempty
    · obtain ⟨w,s⟩ := e
      exact ⟨_,fun v n => h f m v n w s⟩
    rw [not_nonempty_iff_eq_empty.mp e]
    exact ⟨true,by simp⟩
  let g : State := fun v => if Live P.C v then f v else b
  have k (v) (q : Live P.C v) : g v=f v := if_pos q
  refine ⟨g,a.legal.mpr ⟨m.eqOn a.lp k,(legal_const Q b).eqOn a.rp ?_⟩,k⟩
  intro v q
  by_cases i : Live P.C v
  · exact (k _ i).trans (u _ ((a.common _).mp ⟨i,q⟩))
  exact if_neg i

theorem extend_varies (e : P.C=areaOf A) (h : UniformOn P U) (x : Varies P p) :
    Varies (overlay P Q U) p := by
  obtain ⟨m,f,r,v,s,w,t,d⟩ := x
  obtain ⟨g,l,z⟩ := a.extend_state h f r
  have q (u) (i : u ∈ corners p) : Live P.C u := by
    rw [e,← live_repr]
    rw [e] at m
    exact mem_verts.mpr ⟨p,m,i⟩
  exact ⟨.inl m,g,l,v,s,w,t,by rw [z v (q v s),z w (q w t)];exact d⟩

theorem extend_spoke (e : P.C=areaOf A) (h : UniformOn P U) (x : Spoke P p X) :
    Spoke (overlay P Q U) p X := by
  obtain ⟨y,d,w,g⟩ := x
  exact ⟨y,d,a.extend_varies e h w,g⟩

theorem extend_side (e : P.C=areaOf A) (x : SideEnd P X b) (d : Disjoint U (verts X)) :
    SideEnd (overlay P Q U) X b := by
  have s : X ⊆ A := by
    intro p h
    have := x.sub p h
    rwa [e] at this
  have q (u) (i : u ∈ verts X) : Live P.C u := by
    rw [e,← live_repr]
    exact verts_mono s i
  exact ⟨x.size,fun p h => .inl (x.sub p h),fun f m => x.same f (a.legal.mp m).1,
    a.permit_next x.reset q d⟩

theorem extend_mark (e : P.C=areaOf A) (h : UniformOn P U) (x : BranchMark P S b)
    (i : U=verts S) : BranchMark (overlay P Q U) S b := by
  subst U
  obtain ⟨X,Y,p,l,r,d,g,w,v,s,t,u⟩ := x
  exact ⟨X,Y,p,a.extend_side e l d,a.extend_side e r g,d,g,w,a.extend_varies e h v,
    a.extend_spoke e h s,a.extend_spoke e h t,a.extend_spoke e h u⟩

end OverlapAt
end Hex.Honey
