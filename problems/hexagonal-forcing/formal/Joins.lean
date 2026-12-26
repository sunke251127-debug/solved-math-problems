import Valence
namespace Hex.Honey
open Finset
def segs (A D : Finset Pt) := (edges A ∩ edges D).card
def tips (A D : Finset Pt) := (verts A ∩ verts D).card
def joinN (A D : Finset Pt) := tips A D - segs A D
def along (A D : Finset Pt) := (apex A ∩ verts D).card
def twice (A D : Finset Pt) := ((verts A ∩ verts D).filter (fun v => starV D v=2)).card
def mix (A D : Finset Pt) := (apex A ∩ apex D).card
def spanE (A : Finset Pt) := 6*A.card - (edges A).card
def per (A : Finset Pt) := (edges A).card - 3*A.card
variable {A D L : Finset Pt} {v : V} {e : Seg}

theorem segs_symm (A D : Finset Pt) : segs A D=segs D A := by unfold segs;rw [inter_comm]
theorem tips_symm (A D : Finset Pt) : tips A D=tips D A := by unfold tips;rw [inter_comm]
theorem join_symm (A D : Finset Pt) : joinN A D=joinN D A := by
  rw [joinN,joinN,segs_symm,tips_symm]
theorem mixed_symm (A D : Finset Pt) : mix A D=mix D A := by unfold mix;rw [inter_comm]

theorem hit_common (h : e ∈ edges A ∩ edges D) :
    net.left e ∈ verts A ∩ verts D ∧ net.right e ∈ verts A ∩ verts D := by
  obtain ⟨x,y⟩ := mem_inter.mp h
  have a := edges_ends x
  have b := edges_ends y
  exact ⟨mem_inter.mpr ⟨a.1,b.1⟩,mem_inter.mpr ⟨a.2,b.2⟩⟩

theorem joint_stars (d : Disjoint A D) (m : v ∈ verts A ∩ verts D) :
    (starV A v=1 ∧ starV D v=1) ∨ (starV A v=1 ∧ starV D v=2) ∨
    (starV A v=2 ∧ starV D v=1) := by
  have a := star_pos.mpr (mem_inter.mp m).1
  have b := star_pos.mpr (mem_inter.mp m).2
  have u := star_limit (A ∪ D) v
  rw [star_union d] at u
  omega

theorem joint_degree (d : Disjoint A D) (m : v ∈ verts A ∩ verts D) :
    net.degree (edges A ∩ edges D) v =
      1+(if starV D v=2 then 1 else 0)+(if starV A v=2 then 1 else 0) := by
  have h := card_union_add_card_inter ((edges A).filter (net.hit v)) ((edges D).filter (net.hit v))
  have aux : (edges A).filter (net.hit v) ∩ (edges D).filter (net.hit v) =
      (edges A ∩ edges D).filter (net.hit v) := by
    ext; simp only [mem_inter,mem_filter]; tauto
  rw [← filter_union,← edges_union,aux] at h
  change net.degree (edges (A ∪ D)) v + net.degree (edges A ∩ edges D) v =
    net.degree (edges A) v + net.degree (edges D) v at h
  obtain ⟨a,b⟩ := mem_inter.mp m
  have ma : v ∈ verts (A ∪ D) := verts_mono subset_union_left a
  rw [vertex_degree ma,vertex_degree a,
    vertex_degree b,star_union d] at h
  rcases joint_stars d m with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩ <;>
    norm_num [u,w] at h ⊢ <;> omega

theorem join_sum (d : Disjoint A D) :
    2*segs A D=tips A D+twice A D+twice D A := by
  have h := sum_congr (s₁:=verts A ∩ verts D) rfl (fun v m => joint_degree d (v:=v) m)
  rw [hands (fun _ => hit_common),sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← count_sum,← count_sum] at h
  unfold segs tips twice
  rw [inter_comm (verts D) (verts A)]
  exact h

theorem tips_eq (d : Disjoint A D) :
    tips A D=mix A D+twice A D+twice D A := by
  have h (v) (m : v ∈ verts A ∩ verts D) :
      1 = (if starV A v=1 ∧ starV D v=1 then 1 else 0)+
       (if starV D v=2 then 1 else 0)+(if starV A v=2 then 1 else 0) := by
    have := joint_stars d m
    split_ifs <;> omega
  have a := sum_congr (s₁:=verts A ∩ verts D) rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    ← count_sum,← count_sum,← count_sum] at a
  have e : (verts A ∩ verts D).filter (fun v => starV A v=1 ∧ starV D v=1)=apex A ∩ apex D := by
    ext v
    rw [mem_filter,mem_inter,mem_inter,in_apex,in_apex,← star_pos,← star_pos]
    omega
  rw [e] at a
  unfold tips twice mix
  rw [inter_comm (verts D) (verts A)]
  exact a

theorem mixed_twice (d : Disjoint A D) : mix A D=2*joinN A D := by
  have := join_sum d
  have := tips_eq d
  unfold joinN
  omega

theorem tips_formula (d : Disjoint A D) : tips A D=segs A D+joinN A D := by
  have := join_sum d
  have := tips_eq d
  unfold joinN
  omega

theorem split_along (d : Disjoint A D) : along A D+twice D A=tips A D := by
  have h (v) (m : v ∈ verts A ∩ verts D) :
      1=(if starV A v=1 then 1 else 0)+(if starV A v=2 then 1 else 0) := by
    have := joint_stars d m
    split_ifs <;> omega
  have a := sum_congr (s₁:=verts A ∩ verts D) rfl h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    ← count_sum,← count_sum] at a
  have e : (verts A ∩ verts D).filter (fun v => starV A v=1)=apex A ∩ verts D := by
    ext v; simp only [mem_filter,mem_inter,apex]; tauto
  rw [e] at a
  unfold tips along twice
  rw [inter_comm (verts D) (verts A)]
  exact a.symm

theorem along_formula (d : Disjoint A D) : along A D=twice A D+2*joinN A D := by
  have := split_along d
  have := tips_eq d
  have := mixed_twice d
  omega

theorem join_chi (d : Disjoint A D) : chi (A ∪ D)+(joinN A D:ℤ)=chi A+chi D := by
  have t := tips_formula d
  unfold tips segs at t
  have u := card_union_add_card_inter (verts A) (verts D)
  have w := card_union_add_card_inter (edges A) (edges D)
  unfold chi
  rw [verts_union,edges_union,card_union_of_disjoint d]
  omega

theorem join_per (d : Disjoint A D) : per (A ∪ D)+segs A D=per A+per D := by
  have e := (size_edges A).1
  have f := (size_edges D).1
  have g := (size_edges (A ∪ D)).1
  have z := card_union_add_card_inter (edges A) (edges D)
  unfold per segs
  rw [card_union_of_disjoint d,edges_union] at g ⊢
  omega

theorem per_all (A : Finset Pt) : per A+spanE A=3*A.card := by
  have := size_edges A
  unfold per spanE
  omega

theorem chi_span (A : Finset Pt) : chi A+(spanE A:ℤ)=A.card+((buried A).card:ℤ) := by
  have := trios A
  have := size_edges A
  unfold chi spanE
  omega

theorem apex_per (A : Finset Pt) : ((apex A).card:ℤ)=per A+3*chi A := by
  have := curvature A
  have := size_edges A
  unfold chi per
  omega

theorem Flat.chi_eq (h : Flat A) : chi A=1 := (flat_iff h.non h.linked).mp h

theorem Flat.shell (h : Flat A) : (apex A).card=per A+3 ∧ per A ≤ 2*A.card+1 := by
  have := h.chi_eq
  have := apex_per A
  have := chi_span A
  have := per_all A
  omega
end Hex.Honey
