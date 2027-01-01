import RadialOrbits

/-! The product domains cover all attainable double groupings, including ties, and no others. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Five.Hearth
variable {U V : Multiset ℕ} {q : ℕ}
variable {s r : DuoKey}

def pairCatalog (n : ℕ) := results2 n ∪ results4 n

theorem listed_pair (m : F∈pairCatalog n) :
    Occurs (degree n) F ∧ F.card=2 := by
  rcases mem_union.mp m with m|m
  · obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,p,rfl⟩ := mem_image.mp m
    rw [small_mem] at p
    obtain ⟨A,T,l⟩ := few_rays (show Few n a (b+1) c (d+1) by unfold Few;omega)
    exact ⟨l.occurs,by simp [outputPair]⟩
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,p,rfl⟩ := mem_image.mp m
  rw [large_mem] at p
  obtain ⟨A,T,l⟩ := many_rays
    (show Many n (a+1) (a+1+b) (c+1) (c+1+d) by unfold Many;omega)
  exact ⟨l.occurs,by simp [outputPair]⟩

theorem pair_side (p : 0<x) (s : 0<y) :
    ∃ a b, 2+2*a+b=x+y ∧ side4 n (a,b)=face (cells n) x y := by
  rcases le_total x y with h|h
  · refine ⟨x-1,y-x,by omega,?_⟩
    change face _ (x-1+1) (x-1+1+(y-x))=_
    rw [show x-1+1+(y-x)=y by omega,show x-1+1=x by omega]
  refine ⟨y-1,x-y,by omega,?_⟩
  change face _ (y-1+1) (y-1+1+(x-y))=_
  rw [show y-1+1+(x-y)=x by omega,show y-1+1=y by omega,face,face,Nat.add_comm y x]
  exact reverse_last _ _ _

theorem pair_cover (p : Profile (cells n) n q U V) :
    U ::ₘ V ::ₘ 0 ∈ pairCatalog n := by
  obtain ⟨x,y,u,v,⟨_,m,rfl,rfl⟩|⟨_,m,rfl,rfl⟩⟩ := p
  · unfold Few at m
    refine mem_union_left _ (mem_image.mpr ⟨((x,y-1),(u,v-1)),small_mem.mpr (by omega),?_⟩)
    simp only [outputPair,side2,show y-1+1=y by omega,show v-1+1=v by omega]
  obtain ⟨a,b,e,l⟩ := pair_side (n:=n) m.1 m.2.1
  obtain ⟨c,d,f,g⟩ := pair_side (n:=n) m.2.2.1 m.2.2.2.1
  unfold Many at m
  refine mem_union_right _ (mem_image.mpr ⟨((a,b),(c,d)),large_mem.mpr (by omega),?_⟩)
  simp only [outputPair,l,g]

theorem pair_exact : F∈pairCatalog n ↔ Occurs (degree n) F ∧ F.card=2 := by
  refine ⟨listed_pair,?_⟩
  rintro ⟨a,c⟩
  obtain ⟨m,q,U,V,h,p,rfl⟩ := (pairs_iff (by unfold degree;omega) c).mp a
  have e : m=n := by unfold degree at h;omega
  subst m
  exact pair_cover p

theorem pair_total (n : ℕ) :
    2*((pairCatalog n).card:ℤ) = Shores.Annual.ways 3 [1,1,1,1] n +
      Shores.Annual.ways 3 [2,2] n + Shores.Annual.ways 4 [2,2,1,1,1] n +
      Shores.Annual.ways 4 [4,2,1] n := by
  rw [pairCatalog,card_union_of_disjoint (results_disjoint n),
    ← packingA,← packingB,← packingC,← packingD]
  have r := results2_card n
  have s := results4_card n
  omega

end Radial
end Hex.Honey
