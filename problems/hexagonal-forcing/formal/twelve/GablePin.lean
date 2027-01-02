import GableAnchor

/-! Read a branch in reverse. The six-cell terminal and both other branches stay in the component of the cut. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Gable
open World Grow Grow.Rooms Pendants
variable {A B C S T X Y Z U W R L J K : Finset Pt} {p q : Pt}
  {k l m n d e : ℕ} {c : Bool} {F : Chart c}

def Marked (A Z : Finset Pt) := ∃ u ∈ patterns, WindowAt A Z u

theorem marked (a : SupportedPivot A Z true k) (l : 3≤k) (n : A.card=H k)
    (w : Z.card=6) : Optimal A k ∧ HasTriple A ∧ Marked A Z := by
  obtain ⟨⟨P,M⟩,p,f⟩ := a.witness
  change P=areaOf A at p
  subst P
  let D : World := ⟨A,M,a.flat,f.perfect⟩
  have u := needed_optimum (by omega : 1≤k) n a.flat rfl f.perfect f.need
  obtain ⟨t,y,q⟩ := World.pivot_triple (D:=D) u l a.sub w f
  refine ⟨u,⟨D,rfl,t,y⟩,?_⟩
  rw [← q]
  exact pattern_here (D:=D) (by omega) u t

structure Wing (A S X : Finset Pt) : Prop where
  sub : X ⊆ A
  seen : ∃ U, Ray A S U ∧ S ∪ U=A \ X

theorem Wing.same (x : Wing A S X) (y : Wing A T Y) (e : A \ X=A \ Y) :
    S=T ∧ X=Y := by
  obtain ⟨_,p,h⟩ := x.seen
  obtain ⟨_,q,g⟩ := y.seen
  refine ⟨(p.equal q (h.trans (e.trans g.symm))).1,?_⟩
  ext v
  have q := Finset.ext_iff.mp e v
  have l : v ∈ X → v ∈ A := fun h => x.sub h
  have r : v ∈ Y → v ∈ A := fun h => y.sub h
  simp only [mem_sdiff] at q
  tauto

theorem Wing.map (x : Wing A S X) (F : Chart c) :
    Wing (A.image F.f) (S.image F.f) (X.image F.f) := by
  obtain ⟨U,r,h⟩ := x.seen
  exact ⟨image_mono F.f x.sub,U.image F.f,r.map F,by rw [← image_union,h,image_sdiff _ _ F.inj]⟩

theorem Wing.here (x : Wing A S X) (h : (A \ X).card=d) : A \ X ∈ read A d := by
  obtain ⟨U,q,t⟩ := x.seen
  rw [← t] at h ⊢
  exact q.here h

structure Neck (S X : Finset Pt) (p : Pt) : Prop where
  pin : p ∈ X
  face : ∀ x ∈ S, Adj p x
  free : ∀ x ∈ S, ∀ y ∈ X, Adj x y → y=p

theorem take_wing (u : Marked (B ∪ X) Z) (q : Z ⊆ B)
    (s : S ⊆ Z) (h : S.Nonempty) (g : Neck S X p)
    (b : Meets B) (r : Disjoint B X) (j : Apart (B \ S) X) : Wing (B ∪ X) S X := by
  have d : BoundaryAt (B ∪ X) B p := by
    intro x i y v f e
    have o := (mem_union.mp v).resolve_left e
    by_cases z : x ∈ S
    · exact g.free _ z _ o f
    exact False.elim (j _ (mem_sdiff.mpr ⟨i,z⟩) y o (.inr f))
  have x : p ∈ B ∪ X := mem_union_right _ g.pin
  have m : p ∉ B := disjoint_right.mp r g.pin
  have side : Side (B ∪ X) p B := by
    obtain ⟨x₁,e⟩ := h
    refine ⟨subset_union_left,x,m,b,d,Z,q,⟨x₁,s e,g.face _ e⟩,?_⟩
    obtain ⟨w,l,_,c,F,n,z⟩ := u
    exact ⟨w,l,q.trans (subset_insert ..),c,F,n,(local_spots subset_union_left x q d).symm.trans z⟩
  have w : S ∪ (B \ S)=B := union_sdiff_of_subset (s.trans q)
  refine ⟨subset_union_right,B \ S,⟨p,by rw [w];exact side,g.face,?_⟩,?_⟩
  · intro y n t
    exact j _ n p g.pin (.inr t.symm)
  rw [w,union_sdiff_cancel_right r]

end Shores.Gable
end Hex.Honey
