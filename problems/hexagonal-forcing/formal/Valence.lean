import Loads
import Flat
namespace Hex.Honey
open Finset

section
variable {α β : Type}
theorem count_sum (A : Finset α) (P : α → Prop) [DecidablePred P] :
    (A.filter P).card = ∑ a ∈ A, if P a then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem double (A : Finset α) (S : Finset β) (R : α → β → Prop)
    [∀ a, DecidablePred (R a)] :
    (∑ a ∈ A, (S.filter (R a)).card) = ∑ b ∈ S, (A.filter (R · b)).card := by
  simp_rw [count_sum]
  rw [sum_comm]

theorem over_union [DecidableEq β] (A : Finset α) (F : α → Finset β) (S : Finset β) :
    (∑ a ∈ A, (F a ∩ S).card) = ∑ b ∈ S, (A.filter fun a => b ∈ F a).card := by
  rw [← double A S (fun a b => b ∈ F a)]
  refine sum_congr rfl (fun a _ => ?_)
  rw [filter_mem_eq_inter,inter_comm]

theorem indicators {A : Finset α} {f g : α → ℕ} {P : α → Prop} [DecidablePred P]
    (h : ∀ a ∈ A, f a = g a + if P a then 1 else 0) :
    ∑ a ∈ A, f a = (∑ a ∈ A, g a) + (A.filter P).card := by
  rw [sum_congr rfl h,sum_add_distrib,count_sum]
end

variable {A D : Finset Pt} {v : V} {E : Finset Seg} {S : Finset V}

theorem star_limit (A : Finset Pt) (v : V) : starV A v ≤ 3 := by
  by_cases h : v ∈ verts A
  · obtain ⟨p,m,c⟩ := mem_verts.mp h
    obtain ⟨i,rfl⟩ := mem_corners.mp c
    rw [star_size m]
    split_ifs <;> decide
  · have t := not_nonempty_iff_eq_empty.mp (mt (vertex_star (A:=A) (v:=v)).mpr h)
    rw [starV,t,card_empty]
    decide

theorem star_pos : 0 < starV A v ↔ v ∈ verts A := card_pos.trans vertex_star.symm
theorem star_zero : starV A v=0 ↔ v ∉ verts A := by
  rw [← star_pos,not_lt,nonpos_iff_eq_zero]

theorem star_union (d : Disjoint A D) (v : V) :
    starV (A ∪ D) v=starV A v+starV D v := by
  have h := d.mono (filter_subset (fun p => v ∈ corners p) A)
                   (filter_subset (fun p => v ∈ corners p) D)
  simp only [starV,star,filter_union,card_union_of_disjoint h]

theorem star_single (p : Pt) (v : V) :
    starV {p} v = if v ∈ corners p then 1 else 0 := by
  unfold starV star
  rw [filter_singleton]
  split <;> simp

theorem verts_union (A D : Finset Pt) : verts (A ∪ D)=verts A ∪ verts D := by
  ext; simp only [mem_verts,mem_union]; grind
theorem edges_union (A D : Finset Pt) : edges (A ∪ D)=edges A ∪ edges D := by
  ext; simp only [mem_edges,mem_union]; grind
@[simp] theorem verts_one (p : Pt) : verts {p}=corners p := by simp [verts]
@[simp] theorem edges_one (p : Pt) : edges {p}=sides p := by simp [edges]
@[simp] theorem chi_one (p : Pt) : chi {p}=1 := by simp [chi]

theorem star_sum (A : Finset Pt) (S : Finset V) :
    ∑ v ∈ S, starV A v = ∑ p ∈ A, (corners p ∩ S).card :=
  (over_union A corners S).symm

theorem star_total (A : Finset Pt) :
    ∑ v ∈ verts A, starV A v = 6*A.card := by
  have c (p) (m : p ∈ A) : corners p ⊆ verts A := fun _ t => mem_verts.mpr ⟨p,m,t⟩
  rw [star_sum,sum_congr rfl (fun p m => by rw [inter_eq_left.mpr (c p m),corners_card]) ,
      sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem hands (h : ∀ e ∈ E, net.left e ∈ S ∧ net.right e ∈ S) :
    ∑ v ∈ S, net.degree E v = 2 * E.card := by
  have count (e) (m : e ∈ E) : (S.filter fun v => net.hit v e).card=2 := by
    have a : (S.filter fun v => net.hit v e)={net.left e,net.right e} := by
      ext v
      rw [mem_filter,mem_insert,mem_singleton]
      exact ⟨fun z => z.2.imp Eq.symm Eq.symm,
        fun z => ⟨z.elim (fun u => u.symm ▸ (h e m).1) (fun u => u.symm ▸ (h e m).2),
          z.imp Eq.symm Eq.symm⟩⟩
    have ne : net.left e ≠ net.right e := by simp [net,B,W]
    simp [a,ne]
  unfold Net.degree
  rw [double S E (fun v e => net.hit v e),sum_congr rfl count,sum_const,
    nsmul_eq_mul,Nat.cast_id,mul_comm]

def apex (A : Finset Pt) := (verts A).filter fun v => starV A v=1
def buried (A : Finset Pt) := (verts A).filter fun v => starV A v=3
theorem in_apex : v ∈ apex A ↔ starV A v=1 := by
  rw [apex,mem_filter,← star_pos]; omega
theorem in_buried : v ∈ buried A ↔ starV A v=3 := by
  rw [buried,mem_filter,← star_pos]; omega

theorem curvature (A : Finset Pt) :
    (apex A).card+2*(edges A).card=3*(verts A).card := by
  have aux (v) (m : v ∈ verts A) :
      3 = net.degree (edges A) v + if starV A v=1 then 1 else 0 := by
    rw [vertex_degree m]; split <;> decide
  have h := sum_congr (s₁:=verts A) rfl aux
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,hands (fun _ => edges_ends),
    ← count_sum] at h
  unfold apex
  omega

theorem trios (A : Finset Pt) :
    6*A.card+(verts A).card=2*(edges A).card+(buried A).card := by
  have aux (v) (m : v ∈ verts A) :
      starV A v+1=net.degree (edges A) v + if starV A v=3 then 1 else 0 := by
    rw [vertex_degree m]
    have := star_pos.mpr m
    have := star_limit A v
    split_ifs <;> omega
  have h := sum_congr (s₁:=verts A) rfl aux
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    hands (fun _ => edges_ends),star_total,← count_sum] at h
  exact h

theorem size_edges (A : Finset Pt) : 3*A.card ≤ (edges A).card ∧ (edges A).card ≤ 6*A.card := by
  have u := sum_le_sum (s:=verts A) (f:=starV A) (g:=net.degree (edges A)) (by
    intro v m
    rw [vertex_degree m]
    have := star_limit A v
    split <;> omega)
  rw [star_total,hands (fun _ => edges_ends)] at u
  have q := card_biUnion_le (s:=A) (t:=sides)
  simp only [sides_card,sum_const,nsmul_eq_mul,Nat.cast_id] at q
  unfold edges at *
  omega
end Hex.Honey
