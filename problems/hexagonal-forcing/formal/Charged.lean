import TwoSocket

/-! A statewise form of the pin inequality. Each port that has not
been silenced contributes a pin on its branch. The central region can
spend this credit when its two ports are held fixed. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

noncomputable def toll (U : Finset V) (b : Bool) (f : State) : ℕ :=
  if ∀ v ∈ U, f v=b then 0 else 1

def HeldAt (P : Patch) (U : Finset V) (k : ℕ) (f : State) := ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
      (∃ v, Live P.C v ∧ g v ≠ f v) ∧ (∀ v ∈ U, g v=f v)

def FreeAt (P : Patch) (U : Finset V) (b : Bool) (k : ℕ) (f : State) := ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
      (∃ v, Live P.C v ∧ g v ≠ f v) ∧
      ((∀ v ∈ U, g v=f v) ∨ (∀ v ∈ U, g v=b))

namespace OverlapAt
variable (a : OverlapAt P Q U)
include a

theorem add_at (m₀ : Legal (overlay P Q U) f) (z : Permits P U b) (x : HeldAt P (U ∪ Z) k f) (y : FreeAt Q U b l f)
    (h : ∀ v ∈ Z, Live P.C v) (d : Disjoint U Z) :
    HeldAt (overlay P Q U) Z (k+l) f := by
  intro s t
  obtain ⟨i,j⟩ := a.legal.mp m₀
  have sz := card_filter_add_card_filter_not (s:=s) (Live Q.C)
  by_cases r : (s.filter (Live Q.C)).card<l
  · obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := y _ r
    let g' : State := fun v => if Live Q.C v then g v else f v
    have onQ (v) (h : Live Q.C v) : g' v=g v := if_pos h
    have off (v) (h : ¬ Live Q.C v) : g' v=f v := if_neg h
    have keep (v) (p : Live P.C v) (nu : v ∉ U) : g' v=f v :=
      off v (fun l => nu ((a.common v).mp ⟨p,l⟩))
    refine ⟨g',a.legal.mpr ⟨?_,e.eqOn a.rp onQ⟩,?_,⟨v,live_union.mpr (.inr w),?_⟩,fun v b => off v (a.outside h d b)⟩
    · rcases u with u|u
      · apply i.eqOn a.lp
        intro p z
        by_cases b : p ∈ U
        · exact (onQ p ((a.common p).mpr b).2).trans (u p b)
        exact keep _ z b
      exact z _ i _ keep (fun v b => (onQ v ((a.common _).mpr b).2).trans (u v b))
    · intro v m _
      by_cases b : Live Q.C v
      · exact (onQ v b).trans (q v (mem_filter.mpr ⟨m,b⟩) b)
      exact off v b
    rw [onQ _ w]
    exact n
  obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := x (s.filter fun v => ¬ Live Q.C v) (by omega)
  let g' : State := fun v => if Live Q.C v then f v else g v
  have onP (p) (r : Live P.C p) : g' p=g p := by
    by_cases b : Live Q.C p
    · exact (if_pos b).trans (u p (mem_union_left _ ((a.common _).mp ⟨r,b⟩))).symm
    exact if_neg b
  refine ⟨g',a.legal.mpr ⟨e.eqOn a.lp onP,j.eqOn a.rp (fun _ l => if_pos l)⟩,
    ?_,⟨v,live_union.mpr (.inl w),?_⟩,fun v b => (onP _ (h _ b)).trans (u _ (mem_union_right _ b))⟩
  · intro v m b
    by_cases o : Live Q.C v
    · exact if_pos o
    exact (if_neg o).trans (q v (mem_filter.mpr ⟨m,o⟩) ((live_union.mp b).resolve_right o))
  rw [onP _ w]
  exact n

end OverlapAt
structure Credit (A S T : Finset Pt) (b c : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  two : Flat T
  lsub : S ⊆ A
  rsub : T ⊆ A
  separate : Apart S T
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ Held P (verts S) ∧ Held P (verts T) ∧
    Permits P (verts S) b ∧ Permits P (verts T) c ∧ ∀ f, Legal P f →
      HeldAt P (verts S ∪ verts T) (k-toll (verts S) b f-toll (verts T) c f) f

structure BranchCredit (S X : Finset Pt) (b : Bool) (l : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  witness : ∃ Q : Patch, Q.C=areaOf (S ∪ X) ∧ Perfect Q ∧ UniformOn Q (verts S) ∧
    ∀ f, Legal Q f → FreeAt Q (verts S) b (l+toll (verts S) b f) f

theorem Credit.fork (a : Credit A S T b c k) (x : BranchCredit S X b l) (y : BranchCredit T Y c m)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (positive : 1 ≤ k+l+m) (count : A.card+X.card+Y.card=H (k+l+m)) :
    Optimal (A ∪ X ∪ Y) (k+l+m) := by
  obtain ⟨P,p,pf,h1,h2,z1,z2,cost⟩ := a.witness
  obtain ⟨Q,q,qf,s1,c1⟩ := x.witness
  obtain ⟨R,r,rf,s2,c2⟩ := y.witness
  have xy := CommonDisk.meet a.one a.lsub u
  have v' : Apart ((A ∪ X) \ T) Y := by
    apply (v.symm.add w.symm).symm.sub
    intro i hi
    obtain ⟨g,n⟩ := mem_sdiff.mp hi
    exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,n⟩))
  have yz := CommonDisk.meet a.two (a.rsub.trans subset_union_left) v'
  have eq1 : A ∪ (S ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr a.lsub]
  have eq2 : A ∪ X ∪ (T ∪ Y)=A ∪ X ∪ Y := by
    rw [← union_assoc,union_eq_left.mpr (a.rsub.trans subset_union_left)]
  have f := xy.join a.flat x.flat
  rw [eq1] at f
  have j := yz.join f y.flat
  rw [eq2] at j
  have b1 := xy.overlap_at p q pf qf h1 s1
  have west : ∀ i ∈ verts T, Live P.C i := by
    intro i hi
    rw [p,← live_repr]
    exact verts_mono a.rsub hi
  have oe := overlay_cells (U:=verts S) p q
  rw [eq1] at oe
  have b2 := yz.overlap_at oe r b1.perfect rf (b1.hold_next h2 west a.separate.vertices) s2
  have endp := overlay_cells (U:=verts T) oe r
  rw [eq2] at endp
  have fee : Need (overlay (overlay P Q (verts S)) R (verts T)) (k+l+m) := by
    intro f h s t
    obtain ⟨h₁,h₂⟩ := b2.legal.mp h
    obtain ⟨h₀,h₃⟩ := b1.legal.mp h₁
    have first := b1.add_at h₁ z1 (cost f h₀) (c1 f h₃) west a.separate.vertices
    have second := b2.add_at (Z:=∅) h (b1.permit_next z2 west a.separate.vertices)
      (k:=k-toll (verts S) b f-toll (verts T) c f + (l+toll (verts S) b f))
      (by simpa using first) (c2 f h₂) (by simp) (by simp)
    obtain ⟨g,o,i,w,_⟩ := second s (by omega)
    exact ⟨g,o,i,w⟩
  refine needed_optimum positive ?_ j endp b2.perfect fee
  have ax := disjoint_patch x.clear u
  have ay := disjoint_patch y.clear v
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,w.disj⟩),
    card_union_of_disjoint ax,count]

end Hex.Honey
