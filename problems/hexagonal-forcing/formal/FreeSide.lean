import FaceEdges
namespace Hex.Honey
open Finset
variable {A L D : Finset Pt} {v : V} {p : Pt} {e : Seg}

theorem even_interface (d : Disjoint A D) (j : joinN A D=0) (v : V) :
    net.degree (edges A ∩ edges D) v % 2 = 0 := by
  by_cases m : v ∈ verts A ∩ verts D
  · have z := mixed_twice d
    rw [mix,j,mul_zero,card_eq_zero] at z
    have a : ¬ (starV A v=1 ∧ starV D v=1) := by
      intro t
      have x := mem_inter.mpr ⟨in_apex.mpr t.1,in_apex.mpr t.2⟩
      rw [z] at x
      exact notMem_empty _ x
    have g := (joint_stars d m).resolve_left a
    rw [joint_degree d m]
    rcases g with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r]
  have z : (edges A ∩ edges D).filter (net.hit v) = ∅ := by
    ext e
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨t,a|a⟩
    · exact m (a ▸ (hit_common t).1)
    · exact m (a ▸ (hit_common t).2)
  simp [Net.degree,z]

theorem constant_face (m : Meets A) (h : L ⊆ A) (z : rim L ⊆ rim A) (l : L.Nonempty) :
    L=A := by
  obtain ⟨p,g⟩ := l
  refine Subset.antisymm h (fun q mq => m (fun p => p ∈ L) ?_ p (h g) g q mq)
  rintro q a r b ⟨i,rfl⟩ t
  by_contra n
  have x := (side_rim ..).mp (z ((side_rim ..).mpr (.inl ⟨t,n⟩)))
  exact x.elim (fun y => y.2 b) (fun y => y.2 a)

theorem apex_rim (a : v ∈ apex A) : ∃ e ∈ rim A, net.hit v e := by
  obtain ⟨p,m,g⟩ := mem_verts.mp (mem_filter.mp a).1
  obtain ⟨i,rfl⟩ := mem_corners.mp g
  have n := in_apex.mp a
  rw [star_size m] at n
  have t : p+dir i ∉ A := by
    intro b
    rw [if_pos b] at n
    omega
  exact ⟨_,(side_rim ..).mpr (.inl ⟨m,t⟩),(side_hit ..).mpr (.inl rfl)⟩

theorem Flat.join_positive (h : Flat A) (d : Disjoint A D) (n : 0 < segs A D)
    (a : v ∈ apex A) (free : v ∉ verts D) : 0 < joinN A D := by
  by_contra! j
  obtain ⟨u,b⟩ := some_vertex h.non
  obtain ⟨L,s,x⟩ := h.fill u b (Net.mem_cycles.mpr
      ⟨(show edges A ∩ edges D ⊆ edges A from inter_subset_left),
       fun w _ _ => even_interface d (Nat.eq_zero_of_le_zero j) w⟩)
  have y : L.Nonempty := by
    by_contra k
    rw [not_nonempty_iff_eq_empty] at k
    rw [segs,← x,k,rim_empty,card_empty] at n
    exact lt_irrefl _ n
  have sub : rim L ⊆ rim A := by rw [x];exact shared_rim d
  rw [constant_face h.linked s sub y] at x
  obtain ⟨e,m,g⟩ := apex_rim a
  rw [x] at m
  exact free ((v_iff ..).mpr ⟨e,(mem_inter.mp m).2,g⟩)
end Hex.Honey
