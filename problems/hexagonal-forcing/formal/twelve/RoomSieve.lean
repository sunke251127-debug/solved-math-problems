import RoomRosters

/-! Every terminal of every optimum of order at least three has one of the seven shapes. The proof uses the size bound, colour constraints and non-interference of two different branches. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

open Rooms

theorem plain_pair (hk : 3≤k) (a : Optimal D.A k) (n : D.numRegion t=2) :
    ∃ i j, i≠j ∧ t ∈ D.split.neighbors i ∧ t ∈ D.split.neighbors j ∧ (D.figures j).D=0 := by
  obtain ⟨i,x,j,y,d⟩ := one_lt_card.mp (show 1<(D.adjacentAreas t).card by rw [D.area_card,n];decide)
  by_cases h : 0<(D.figures i).D
  · exact ⟨_,_,d,D.at_area.mp x,D.at_area.mp y,Nat.eq_zero_of_not_pos
      (fun b => d (D.positive_unique hk a b h))⟩
  exact ⟨_,_,d.symm,D.at_area.mp y,D.at_area.mp x,Nat.eq_zero_of_not_pos h⟩

theorem room_choices (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    Within Rooms.forms (D.room t.val) := by
  letI := D.area_non (k:=k) (by omega) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  have e := D.area_pos t
  have h := D.trim_optimal hk a t
  have v := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  rcases (show D.numRegion t=1 ∨ D.numRegion t=2 ∨ D.numRegion t=3 by omega) with r|r|r
  · obtain ⟨i,y⟩ := D.split.not_alone t
    obtain ⟨F,f⟩ := D.dock_exists (h.small i) y
    have w : {F.f (1,0),F.f (0,1)} ⊆ D.room t.val :=
      insert_subset f.left (singleton_subset_iff.mpr f.right)
    have g := eq_of_subset_of_card_le w (by
      have p := F.ne (by decide +kernel : ((1,0):Pt)≠(0,1))
      rw [h.size,r,card_pair p])
    apply within_of_reads (F:=F) read_one
    simp [basePair,g]
  · obtain ⟨i,j,d,x,y,p⟩ := D.plain_pair hk a r
    obtain ⟨F,g⟩ := D.dock_exists (h.small j) y
    obtain ⟨L,m,w,_⟩ := D.room_at_pair hk a r x g d p
    exact within_of_reads (F:=F) (read_two L m) w
  have m := (D.at_fork 3).mpr r
  obtain ⟨i,p,q⟩ := D.ternary_root hk a m
  obtain ⟨F,g⟩ := D.dock_exists (h.small i) (D.at_joint.mp q).1
  obtain ⟨R,b,w,_⟩ := D.room_at_fork hk a p m g
  exact within_of_reads (F:=F) (read_three R b) w

theorem room_unique (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    ∃! X : List Pt, X ∈ Rooms.forms ∧ Congruent X.toFinset (D.room t.val) := by
  obtain ⟨X,h,q⟩ := D.room_choices hk a t
  refine ⟨X,⟨h,q⟩,fun Y b => ?_⟩
  exact List.inj_on_of_nodup_map no_repeats b.1 h (b.2.trans q.symm).invariant

end Hex.Honey.World
