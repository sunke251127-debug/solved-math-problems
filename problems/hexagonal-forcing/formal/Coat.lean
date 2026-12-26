import FaceEdges
namespace Hex.Honey
open Finset

def coat (A D : Finset Pt) := A.biUnion nbr \ (A ∪ D)
variable {A D S : Finset Pt} {u v : Pt} {w : V}

theorem in_coat : u ∈ coat A D ↔ (∃ v ∈ A, Adj v u) ∧ u ∉ A ∧ u ∉ D := by
  simp only [coat,mem_sdiff,mem_biUnion,mem_nbr,mem_union,not_or]

theorem coat_left (A D : Finset Pt) : Disjoint A (coat A D) :=
  disjoint_left.mpr fun _ m c => (in_coat.mp c).2.1 m
theorem coat_right (A D : Finset Pt) : Disjoint (coat A D) D :=
  disjoint_left.mpr fun _ c => (in_coat.mp c).2.2

theorem Meets.adjoin (h : Meets A) (cover : ∀ p ∈ S, ∃ q ∈ A, Adj q p) :
    Meets (A ∪ S) := by
  intro P step u mu pu v mv
  have lift (w) (m : w ∈ A ∪ S) : ∃ q ∈ A, P w ↔ P q := by
    rcases mem_union.mp m with hx|hx
    · exact ⟨_,hx,Iff.rfl⟩
    obtain ⟨q,a,g⟩ := cover w hx
    exact ⟨q,a,step _ m q (mem_union_left _ a) g.symm,step _ (mem_union_left _ a) w m g⟩
  obtain ⟨p,mp,r⟩ := lift u mu
  obtain ⟨q,mq,s⟩ := lift v mv
  exact s.mpr (h P (fun _ a _ b => step _ (mem_union_left _ a) _ (mem_union_left _ b))
    p mp (r.mp pu) q mq)

theorem Meets.coated (h : Meets A) (D : Finset Pt) : Meets (A ∪ coat A D) :=
  h.adjoin (fun _ m => (in_coat.mp m).1)

theorem coat_side (m : u ∈ A) (i : I) :
    u+dir i ∈ A ∨ u+dir i ∈ D ∨ u+dir i ∈ coat A D := by
  by_cases a : u+dir i ∈ A
  · exact .inl a
  by_cases d : u+dir i ∈ D
  · exact .inr (.inl d)
  exact .inr (.inr (in_coat.mpr ⟨⟨u,m,i,rfl⟩,a,d⟩))

theorem coat_stars (d : Disjoint A D) (m : w ∈ apex A) :
    starV D w+starV (coat A D) w=2 := by
  have s := in_apex.mp m
  obtain ⟨p,g,z⟩ := mem_verts.mp (mem_filter.mp m).1
  obtain ⟨i,rfl⟩ := mem_corners.mp z
  have d' := disjoint_union_right.mpr ⟨d,coat_left A D⟩
  have x (j) : p+dir j ∈ A ∪ (D ∪ coat A D) := by
    rw [mem_union,mem_union]
    exact coat_side g j
  have t := (star_full (mem_union_left (D ∪ coat A D) g) i).mpr ⟨x _,x _⟩
  rw [star_union d',star_union (coat_right A D).symm,s] at t
  omega

theorem coat_join (d : Disjoint A D) : joinN A (coat A D)=joinN A D := by
  have e : apex A ∩ apex (coat A D)=apex A ∩ apex D := by
    ext v
    rw [mem_inter,mem_inter]
    apply and_congr_right
    intro m
    rw [in_apex,in_apex]
    have := coat_stars d m
    omega
  have a := mixed_twice (coat_left A D)
  have b := mixed_twice d
  unfold mix at a b
  rw [e] at a
  omega

theorem coat_segs (d : Disjoint A D) : segs A D + segs A (coat A D) = 2*per A := by
  let S := edges A ∩ edges D
  let L := edges A ∩ edges (coat A D)
  have all : S ∪ L = rim A := by
    refine Subset.antisymm (union_subset (shared_rim d) (shared_rim (coat_left A D))) ?_
    intro e m
    obtain ⟨p,a,i,n,rfl⟩ := mem_rim.mp m
    rcases (coat_side (D:=D) a i).resolve_left n with b|b
    · exact mem_union_left _ (mem_inter.mpr ⟨has_edge a i,(mem_side_edges ..).mpr (.inr b)⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨has_edge a i,(mem_side_edges ..).mpr (.inr b)⟩)
  have apart : Disjoint S L := by
    rw [disjoint_left]
    intro e h g
    obtain ⟨p,m,z⟩ := mem_edges.mp (mem_inter.mp h).1
    obtain ⟨i,rfl⟩ := mem_sides.mp z
    have a := ((mem_side_edges ..).mp (mem_inter.mp h).2).resolve_left (disjoint_left.mp d m)
    have b := ((mem_side_edges ..).mp (mem_inter.mp g).2).resolve_left
      (disjoint_left.mp (coat_left A D) m)
    exact (in_coat.mp b).2.2 a
  rw [← (internal_count A).2,← all,card_union_of_disjoint apart]
  rfl
end Hex.Honey
