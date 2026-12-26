import Joins

namespace Hex.Honey
open Finset
def multiplicity (A : Finset Pt) (e : Seg) := (A.filter fun p => e ∈ sides p).card
def common (A : Finset Pt) := (edges A).filter (fun e => multiplicity A e=2)
def links (A : Finset Pt) (p : Pt) := univ.filter (fun i : I => p+dir i ∈ A)
def degreeA (A : Finset Pt) (p : Pt) := (links A p).card
variable {A D : Finset Pt} {p q : Pt} {e : Seg} {i : I}

theorem in_links : i ∈ links A p ↔ p+dir i ∈ A := by simp [links]
theorem links_non : (links A p).Nonempty ↔ ∃ q ∈ A, Adj p q := by
  constructor
  · rintro ⟨i,m⟩
    exact ⟨_,in_links.mp m,i,rfl⟩
  · rintro ⟨q,m,i,rfl⟩
    exact ⟨i,in_links.mpr m⟩

theorem mult_side (h : p ∈ A) (i : I) :
    multiplicity A (side p i)=1+(if p+dir i ∈ A then 1 else 0) := by
  have a : A.filter (fun q => side p i ∈ sides q) = ({p,p+dir i}:Finset Pt).filter (· ∈ A) := by
    ext q; simp only [mem_filter,side_cell,mem_insert,mem_singleton,and_comm]
  have ne : p ≠ p+dir i := Adj.ne ⟨i,rfl⟩
  rw [multiplicity,a,filter_insert,if_pos h,filter_singleton]
  split <;> simp [ne]

theorem boundary_mult (h : e ∈ edges A) :
    (multiplicity A e=1 ∧ e ∈ rim A) ∨ (multiplicity A e=2 ∧ e ∉ rim A) := by
  obtain ⟨p,m,g⟩ := mem_edges.mp h
  obtain ⟨i,rfl⟩ := mem_sides.mp g
  rw [mult_side m,side_rim]
  by_cases a : p+dir i ∈ A <;> simp [a,m]

theorem mult_sum (A : Finset Pt) (E : Finset Seg) :
    ∑ e ∈ E, multiplicity A e = ∑ p ∈ A, (sides p ∩ E).card :=
  (over_union A sides E).symm

theorem internal_count (A : Finset Pt) :
    (common A).card=spanE A ∧ (rim A).card=2*per A := by
  have h := mult_sum A (edges A)
  have aux (p) (m : p ∈ A) : (sides p ∩ edges A).card=6 := by
    rw [inter_eq_left.mpr (show sides p ⊆ edges A from fun _ t => mem_edges.mpr ⟨p,m,t⟩),
        sides_card]
  rw [sum_congr (s₁:=A) rfl aux,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have k := sum_congr (s₁:=edges A) (f:=multiplicity A)
      (g:=fun e => 1 + if multiplicity A e=2 then 1 else 0) rfl (by
    intro e m
    have := boundary_mult m
    dsimp
    split <;> omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← count_sum] at k
  have sub : common A ∪ rim A=edges A := by
    ext e
    rw [mem_union,common,mem_filter]
    exact ⟨fun t => t.elim And.left (fun a => rim_sub A a),fun m =>
      (boundary_mult m).elim (fun a => .inr a.2) fun a => .inl ⟨m,a.1⟩⟩
  have d : Disjoint (common A) (rim A) := by
    rw [disjoint_left]
    intro e m g
    obtain ⟨me,t⟩ := mem_filter.mp m
    exact ((boundary_mult me).resolve_left (fun a => by omega)).2 g
  have eq := card_union_of_disjoint d
  rw [sub] at eq
  have bd := size_edges A
  rw [h] at k
  change A.card*6=(edges A).card+(common A).card at k
  unfold spanE per
  constructor <;> omega

theorem common_mem (h : p ∈ A) (i : I) :
    side p i ∈ common A ↔ p+dir i ∈ A := by
  rw [common,mem_filter,and_iff_right (has_edge h i),mult_side h]
  split <;> simp_all

theorem card_sides (E : Finset Seg) (p : Pt) :
    (sides p ∩ E).card = (univ.filter (fun i : I => side p i ∈ E)).card := by
  have a : sides p ∩ E = (univ.filter (fun i : I => side p i ∈ E)).image (side p) := by
    ext e
    simp only [mem_inter,mem_sides,mem_image,mem_filter,mem_univ,true_and]
    grind
  rw [a,card_image_of_injective _ (side_inj p)]

theorem degree_internal (A : Finset Pt) :
    ∑ p ∈ A, degreeA A p = 2*spanE A := by
  have f (p) (m : p ∈ A) : (sides p ∩ common A).card=degreeA A p := by
    rw [card_sides,degreeA,links]
    simp_rw [common_mem m]
  have a := mult_sum A (common A)
  rw [sum_congr (s₁:=A) rfl f,sum_congr (s₁:=common A)
    (g:=fun _ => 2) rfl (by intro e m;exact (mem_filter.mp m).2),
    sum_const,nsmul_eq_mul,Nat.cast_id,(internal_count A).1,mul_comm] at a
  exact a.symm

theorem segs_one (h : p ∉ D) : segs {p} D=degreeA D p := by
  rw [segs,edges_one,card_sides]
  simp only [mem_side_edges,h,false_or,degreeA,links]

theorem shared_rim (d : Disjoint A D) :
    edges A ∩ edges D ⊆ rim A := by
  intro e h
  obtain ⟨a,b⟩ := mem_inter.mp h
  obtain ⟨p,m,g⟩ := mem_edges.mp a
  obtain ⟨i,rfl⟩ := mem_sides.mp g
  have n := disjoint_left.mp d m
  have z := (mem_side_edges ..).mp b
  exact (side_rim ..).mpr (.inl ⟨m,fun t => disjoint_left.mp d t (z.resolve_left n)⟩)

theorem degree_cross (d : Disjoint A D) :
    ∑ p ∈ A, degreeA D p = segs A D := by
  have f (p) (m : p ∈ A) : (sides p ∩ (edges A ∩ edges D)).card=degreeA D p := by
    rw [← inter_assoc,inter_eq_left.mpr (show sides p ⊆ edges A from
      fun _ t => mem_edges.mpr ⟨p,m,t⟩)]
    exact (congrArg Finset.card (congrArg (· ∩ edges D) (edges_one p))).symm.trans
      (segs_one (disjoint_left.mp d m))
  have a := mult_sum A (edges A ∩ edges D)
  rw [sum_congr (s₁:=A) rfl f,sum_congr (s₁:=edges A ∩ edges D)
    (g:=fun _ => 1) rfl (by
      intro e m
      exact ((boundary_mult (mem_inter.mp m).1).resolve_right
        (fun h => h.2 (shared_rim d m))).1),sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at a
  exact a.symm

theorem adjacent_segs (d : Disjoint A D) :
    0 < segs A D ↔ ∃ p ∈ A, ∃ q ∈ D, Adj p q := by
  rw [segs,card_pos]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨p,m,g⟩ := mem_edges.mp a
    obtain ⟨i,rfl⟩ := mem_sides.mp g
    exact ⟨p,m,_,((mem_side_edges ..).mp b).resolve_left (disjoint_left.mp d m),i,rfl⟩
  · rintro ⟨p,m,q,h,i,rfl⟩
    exact ⟨_,mem_inter.mpr ⟨has_edge m i,(mem_side_edges ..).mpr (.inr h)⟩⟩
end Hex.Honey
