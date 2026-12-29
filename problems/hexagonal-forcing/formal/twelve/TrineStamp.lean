import TrineLayout
import TrineReach

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow
variable {F : Chart (D.hue t.val)}

theorem elbow_pair (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (m : t ∈ D.forks 3) :
    ∃ i j, i≠r ∧ j≠r ∧ i≠j ∧ t ∈ D.split.neighbors i ∧ t ∈ D.split.neighbors j ∧
      (D.figures i).D=0 ∧ (D.figures j).D=0 := by
  have b := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p m)).1
  have c := card_erase_of_mem b
  rw [D.area_card,(D.at_fork 3).mp m] at c
  obtain ⟨i,u,j,v,n⟩ := one_lt_card.mp (show 1 < ((D.adjacentAreas t).erase r).card by omega)
  obtain ⟨x,y⟩ := mem_erase.mp u
  obtain ⟨z,w⟩ := mem_erase.mp v
  exact ⟨i,j,x,z,n,D.at_area.mp y,D.at_area.mp w,
    Nat.eq_zero_of_not_pos (fun e => x (D.positive_unique hk a p e)),
    Nat.eq_zero_of_not_pos (fun e => z (D.positive_unique hk a p e))⟩

theorem stamp3 (ok : germs.all (trineStep tripods)=true)
    (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (m : t ∈ D.forks 3) (b : D.Dock r t F) :
    ∃ S ∈ stamps3, ∀ x ∈ S, D.PointsTo r t (F.f x) := by
  have h := D.trim_optimal hk a t
  obtain ⟨i,j,ni,nj,n,mi,mj,xi,xj⟩ := D.elbow_pair hk a p m
  obtain ⟨R,d,y,⟨G,g,e⟩,K,c,o⟩ :=
    D.tripod_layout ok h ((D.at_fork 3).mp m) b ni nj n mi mj xi xj
  have x := D.occupies_fence h xi b ni n y g e c o
  have u := D.occupies_fence h xj b nj n.symm y c o g e
  obtain ⟨l,q,w,z,S,v,f⟩ := stamp_applies (P:=fun x => F.f x ∈ D.branchBody i t)
    (Q:=fun x => F.f x ∈ D.branchBody j t) d x u
    (fun _ _ s t => skip_by_chart (G:=F) (D.body_separated n mi mj _ s _ t))
  refine ⟨S,v,fun k hj => ?_⟩
  have r' := f k hj
  simp only [beyond3,List.mem_cons,List.mem_filter,decide_eq_true_eq] at r'
  rcases r' with rfl|rfl|rfl|rfl|⟨r',k'⟩
  · exact D.points_arm ni mi b.link w
  · exact D.points_arm nj mj b.link z
  · exact D.points_arm ni mi b.link (D.through_seat g e).1
  · exact D.points_arm nj mj b.link (D.through_seat c o).1
  apply D.points_end b.link
  refine mem_sdiff.mpr ⟨y.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr r'),?_⟩
  rw [← b.two_cells (h.small r),mem_insert,mem_singleton]
  exact fun v => k' (by simpa [basePair] using v.imp (fun a => F.inj a) (fun a => F.inj a))

end Hex.Honey.World
