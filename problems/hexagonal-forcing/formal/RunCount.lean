import Runs
namespace Hex.Honey
open Finset
variable {A D L : Finset Pt} {c : Bool} {p : Pt} {v : V}

theorem RunsOn.restrict (r : RunsOn A D c) (s : L ⊆ A) : RunsOn L D c :=
  ⟨r.apart.mono_left s,fun _ m => r.pattern _ (s m)⟩

theorem RunsOn.run (r : RunsOn A D c) (m : p ∈ A) (a : 0 < degreeA D p) :
    2 ≤ degreeA D p ∧ six (turn (ringBits D p))+1=degreeA D p ∧
      ∃ i, turn (ringBits D p) i=true := by
  rw [degree_six] at a ⊢
  obtain ⟨h,b⟩ := (checked_runs _ _ (r.pattern p m)).resolve_left (Nat.ne_of_gt a)
  exact ⟨by omega,b⟩

theorem RunsOn.each (r : RunsOn A D c) (m : p ∈ A) :
    six (turn (ringBits D p))+(if 0 < degreeA D p then 1 else 0)=degreeA D p := by
  split
  next t => exact (r.run m t).2.1
  next t =>
    have d := disjoint_singleton_left.mpr (disjoint_left.mp r.apart m)
    have a := join_sum d
    have b := tips_eq d
    rw [segs_one (disjoint_left.mp r.apart m)] at a
    rw [← twice_one (disjoint_left.mp r.apart m)]
    omega

theorem RunsOn.count (r : RunsOn A D c) :
    twice A D+lengthT A D=segs A D ∧ 2*lengthT A D ≤ segs A D ∧
      along D A=lengthT A D+joinN A D := by
  have h := sum_congr (s₁:=A) rfl (fun _ m => r.each m)
  rw [sum_add_distrib,twice_sum r.apart,degree_cross r.apart,← count_sum] at h
  have z : ∀ p ∈ A, 2*(if 0 < degreeA D p then 1 else 0) ≤ degreeA D p := by
    intro p m
    split
    next a => simpa using (r.run m a).1
    next => simp
  have t := sum_le_sum z
  rw [← mul_sum,← count_sum,degree_cross r.apart] at t
  have a := split_along r.apart.symm
  rw [tips_symm,tips_formula r.apart] at a
  unfold lengthT contact
  omega

theorem RunsOn.at_least_three (r : RunsOn A D c) (m : p ∈ A) (t : 0 < degreeA D p) :
    3 ≤ (corners p ∩ verts D).card := by
  have d := disjoint_singleton_left.mpr (disjoint_left.mp r.apart m)
  have a := join_sum d
  rw [tips,verts_one,segs_one (disjoint_left.mp r.apart m),
    twice_one (disjoint_left.mp r.apart m),twice_one_right] at a
  have := r.run m t
  omega

theorem touch_iff (n : p ∉ D) : (corners p ∩ verts D).Nonempty ↔ 0 < degreeA D p := by
  constructor
  · rintro ⟨v,m⟩
    obtain ⟨s,r⟩ := mem_inter.mp m
    obtain ⟨i,rfl⟩ := mem_corners.mp s
    exact hit_adj n i r
  · intro a
    obtain ⟨q,h,i,rfl⟩ := degree_pos.mp a
    exact ⟨_,mem_inter.mpr ⟨has_corner p i,(corner_verts ..).mpr (.inr (.inl h))⟩⟩

theorem RunsOn.supported (r : RunsOn A D c) (m : p ∈ A) (a : 0 < degreeA D p)
    {P : Finset Pt} (s : p ∈ P) : 0 < twice P D := by
  obtain ⟨i,b⟩ := (r.run m a).2.2
  have v : corner p i ∈ bends P D := by
    rw [in_bends,and_iff_right (has_vertex s _),star_out (disjoint_left.mp r.apart m)]
    simp only [turn,Bool.and_eq_true,true_bits] at b
    rw [if_pos b.1,if_pos b.2]
  exact card_pos.mpr (show (bends P D).Nonempty from ⟨_,v⟩)
end Hex.Honey
