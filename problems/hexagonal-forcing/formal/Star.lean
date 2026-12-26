import Border
import Orbit

/-! The three faces and the three incident edges at a physical vertex.
No assumptions about holes are used in this file. -/
namespace Hex.Honey
open Finset
abbrev third (p : Pt) (i : I) := side (p+dir i) (i+2)
def star (A : Finset Pt) (v : V) := A.filter fun p => v ∈ corners p
def starV (A : Finset Pt) (v : V) := (star A v).card
def adj3 (p : Pt) (i : I) : Finset Pt := {p,p+dir i,p+dir (i+1)}
def fork (p : Pt) (i : I) : Finset Seg := {side p i,side p (i+1),third p i}

variable {A D : Finset Pt} {p q : Pt} {i j : I} {e : Seg} {v : V}
theorem dir_pair (p : Pt) (i : I) : p+dir i+dir (i+2) = p+dir (i+1) := by
  rw [add_assoc,show ∀ i : I, dir i+dir (i+2)=dir (i+1) by decide +kernel]

theorem distinct_faces (p : Pt) (i : I) :
    p≠p+dir i ∧ p≠p+dir (i+1) ∧ p+dir i≠p+dir (i+1) :=
  ⟨Adj.ne ⟨i,rfl⟩,Adj.ne ⟨i+1,rfl⟩,(next_adj ..).ne⟩

theorem third_eq (p : Pt) (i : I) : third p i = side (p+dir (i+1)) (i+5) := by
  have g := side_opposite (p+dir i) (i+2)
  rw [dir_pair,show ∀ j : I, j+2+3=j+5 by decide +kernel] at g
  exact g.symm

theorem third_off (p : Pt) (i : I) : third p i ∉ sides p := by
  obtain ⟨a,b,_⟩ := distinct_faces p i
  rw [third,side_cell,dir_pair]
  exact not_or_intro a b

theorem distinct_edges (p : Pt) (i : I) :
    side p i ≠ side p (i+1) ∧ side p i≠third p i ∧ side p (i+1)≠third p i :=
  ⟨fun t => (show ∀ j : I, j≠j+1 by decide +kernel) i (side_inj p t),
   fun h => third_off p i (h ▸ has_side p i),
   fun h => third_off p i (h ▸ has_side p (i+1))⟩

@[simp] theorem adj3_card (p : Pt) (i : I) : (adj3 p i).card=3 := by
  obtain ⟨a,b,c⟩ := distinct_faces p i
  simp [adj3,a,b,c]
@[simp] theorem fork_card (p : Pt) (i : I) : (fork p i).card=3 := by
  obtain ⟨a,b,c⟩ := distinct_edges p i
  simp [fork,a,b,c]

theorem star_eq (p : Pt) (i : I) (A : Finset Pt) :
    star A (corner p i) = A ∩ adj3 p i := by
  ext q
  simp only [star,mem_filter,corner_cell,adj3,mem_inter,mem_insert,mem_singleton]

theorem vertex_star : v ∈ verts A ↔ (star A v).Nonempty := by
  simp only [mem_verts,star,Finset.Nonempty,mem_filter]

theorem star_size (h : p ∈ A) (i : I) : starV A (corner p i) =
    1 + (if p+dir i ∈ A then 1 else 0) + (if p+dir (i+1) ∈ A then 1 else 0) := by
  obtain ⟨a,b,c⟩ := distinct_faces p i
  unfold starV
  rw [star_eq,inter_comm,← filter_mem_eq_inter]
  by_cases m : p+dir i ∈ A <;> by_cases n : p+dir (i+1) ∈ A <;>
    simp [adj3,filter_insert,filter_singleton,h,m,n,a,b,c]

theorem star_full (h : p ∈ A) (i : I) :
    starV A (corner p i)=3 ↔ p+dir i ∈ A ∧ p+dir (i+1) ∈ A := by
  rw [star_size h]; split_ifs <;> simp_all

theorem hit_cell (h : e ∈ sides q) (t : net.hit v e) : v ∈ corners q :=
  t.elim (fun s => s ▸ (sides_ends h).1) fun s => s ▸ (sides_ends h).2

theorem star_edges (m : e ∈ edges A) (t : net.hit (corner p i) e) : e ∈ fork p i := by
  obtain ⟨q,_,g⟩ := mem_edges.mp m
  have z := hit_cell g t
  have a : e ∈ (sides q).filter (net.hit (corner p i)) := mem_filter.mpr ⟨g,t⟩
  rw [corner_cell] at z
  simp only [fork,mem_insert,mem_singleton]
  rcases z with rfl|rfl|rfl
  · rw [corner_filter,mem_insert,mem_singleton] at a
    exact a.imp_right Or.inl
  · rw [← corner_swap p i,corner_filter,
        (show ∀ j : I, j+2+1=j+3 by decide +kernel),side_opposite,mem_insert,mem_singleton] at a
    exact a.elim (fun v => .inr (.inr v)) Or.inl
  · rw [← corner_other p i,corner_filter,
        (show ∀ j : I, j+4+1=j+5 by decide +kernel),← third_eq,
        (show i+4=i+1+3 from (show ∀ j : I, j+4=j+1+3 by decide +kernel) _),
        side_opposite,mem_insert,mem_singleton] at a
    exact .inr a

theorem fork_hits (h : e ∈ fork p i) : net.hit (corner p i) e := by
  simp only [fork,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact (side_hit ..).mpr (.inl rfl)
  · exact (side_hit ..).mpr (.inr (congrArg (corner p)
      ((show ∀ j : I, j+1-1=j by decide +kernel) _)))
  · exact (side_hit ..).mpr (.inl (corner_swap ..))

theorem third_mem (A : Finset Pt) (p : Pt) (i : I) :
    third p i ∈ edges A ↔ p+dir i ∈ A ∨ p+dir (i+1) ∈ A := by
  rw [third,mem_side_edges,dir_pair]

theorem fork_filter (h : p ∈ A) (i : I) :
    (edges A).filter (net.hit (corner p i)) =
      if p+dir i ∈ A ∨ p+dir (i+1) ∈ A then fork p i else {side p i,side p (i+1)} := by
  ext e
  rw [mem_filter]
  have third' := third_mem A p i
  have lhs (t : e ∈ edges A ∧ net.hit (corner p i) e) := star_edges t.1 t.2
  have rhs := @fork_hits p i e
  have a := has_edge h i
  have b := has_edge h (i+1)
  simp only [fork,mem_insert,mem_singleton] at lhs rhs
  split <;> simp only [fork,mem_insert,mem_singleton] <;> grind

theorem corner_degree (h : p ∈ A) (i : I) :
    net.degree (edges A) (corner p i) =
      if p+dir i ∈ A ∨ p+dir (i+1) ∈ A then 3 else 2 := by
  rw [Net.degree,fork_filter h]
  split <;> simp [(distinct_edges p i).1]

theorem vertex_degree (h : v ∈ verts A) :
    net.degree (edges A) v = if starV A v = 1 then 2 else 3 := by
  obtain ⟨p,m,g⟩ := mem_verts.mp h
  obtain ⟨i,rfl⟩ := mem_corners.mp g
  rw [corner_degree m,star_size m]
  by_cases hi : p+dir i ∈ A <;> by_cases hj : p+dir (i+1) ∈ A <;> simp [hi,hj]

theorem degree_at_least (h : v ∈ verts A) : 2 ≤ net.degree (edges A) v := by
  rw [vertex_degree h]; split <;> decide

theorem degree_at_most (A : Finset Pt) (v : V) : net.degree (edges A) v ≤ 3 := by
  by_cases h : v ∈ verts A
  · rw [vertex_degree h]; split <;> decide
  · rw [v_iff] at h
    have e : (edges A).filter (net.hit v) = ∅ := by
      ext a; simp only [mem_filter,notMem_empty,iff_false]
      exact fun z => h ⟨_,z⟩
    rw [Net.degree,e,card_empty]
    decide
end Hex.Honey
