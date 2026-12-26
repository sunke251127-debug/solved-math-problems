import Coat

/-! Euler short proof for the exterior. No boundary order, walk or hole
classification appears in the assumptions or in the proof. -/
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {u : Pt}

theorem apex_one (u : Pt) : apex {u}=corners u := by
  ext v
  rw [in_apex,star_single]
  split <;> simp_all

theorem star_across (d : Disjoint A D) :
    ∑ v ∈ apex A, starV D v = along A D+twice A D := by
  have t (v) (m : v ∈ apex A) :
      starV D v=(if v ∈ verts D then 1 else 0) + if starV D v=2 then 1 else 0 := by
    have a := in_apex.mp m
    have b := star_limit (A ∪ D) v
    rw [star_union d,a] at b
    by_cases z : v ∈ verts D
    · have k := star_pos.mpr z
      rcases (show starV D v=1 ∨ starV D v=2 by omega) with t|t <;> simp [z,t]
    · simp [z,star_zero.mpr z]
  have g := sum_congr (s₁:=apex A) rfl t
  rw [sum_add_distrib,← count_sum,← count_sum,filter_mem_eq_inter] at g
  have eq : (apex A).filter (fun v => starV D v=2) =
      (verts A ∩ verts D).filter (fun v => starV D v=2) := by
    ext v
    rw [mem_filter,mem_filter,in_apex,mem_inter,← star_pos,← star_pos]
    have b := star_limit (A ∪ D) v
    rw [star_union d] at b
    omega
  rw [eq] at g
  exact g

theorem Flat.charge (f : Flat A) (m : u ∈ coat A D) :
    2 ≤ (corners u ∩ apex A).card := by
  obtain ⟨⟨p,mp,h⟩,n,_⟩ := in_coat.mp m
  have d := disjoint_singleton_right.mpr n
  have a := (f.linked.add mp h).upper
  have c := join_chi d
  rw [f.chi_eq,chi_one,union_singleton] at c
  have j := mixed_twice d
  rw [mix,apex_one,inter_comm] at j
  omega

theorem Flat.charge_bound (f : Flat A) (d : Disjoint A D) :
    (coat A D).card+twice A D+joinN A D ≤ (apex A).card := by
  have cap := sum_le_sum (s:=coat A D) (fun _ m => f.charge m)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← star_sum] at cap
  have z := sum_congr (s₁:=apex A) rfl (fun _ m => coat_stars d m)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,star_across d,along_formula d] at z
  omega

theorem Flat.coat_span (f : Flat A) (d : Disjoint A D) :
    (coat A D).card ≤ spanE (coat A D)+joinN A D := by
  have a := (f.linked.coated D).upper
  have b := join_chi (coat_left A D)
  rw [f.chi_eq,coat_join d] at b
  have z := chi_span (coat A D)
  omega

theorem hull_capacity (d : Disjoint A D) (m : Meets A) (k : Meets (A ∪ D))
    {q : ℕ} (n : chi D=q) (a : q ≤ twice A D) :
    3*q ≤ per A+3 := by
  have b : along A D ≤ (apex A).card := card_le_card inter_subset_left
  rw [along_formula d] at b
  have u := join_chi d
  have z := apex_per A
  have ma := m.upper
  have mk := k.upper
  omega

theorem Flat.expansion (f : Flat A) (d : Disjoint A D)
    (m : Meets (A ∪ coat A D ∪ D)) {q l : ℕ} (n : chi D=q)
    (a : q ≤ twice (A ∪ coat A D) D)
    (w : twice A D+l=segs A D) (s : 2*l ≤ segs A D) :
    3*q+joinN A D ≤ 2*A.card+10 := by
  have b := hull_capacity (disjoint_union_left.mpr ⟨d,coat_right A D⟩)
    (f.linked.coated D) m n a
  have t := f.charge_bound d
  have h := f.coat_span d
  have p := per_all (coat A D)
  have c := coat_segs d
  have z := join_per (coat_left A D)
  have e := f.shell
  omega
end Hex.Honey
