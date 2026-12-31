import SmallRooms

/-! The bent four-cell terminal cannot be bordered on both sides by zero-defect regions. This uses the forward exclusion again in the opposite chart. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

open Rooms

theorem bend_table : ∀ L ∈ usableBridges,
    L.side.pose.map (2,-1) ∉ L.room → L.side.pose.map (-1,2) ∉ L.room → mark2 L.room≠34 := by
  decide +kernel

theorem bend_touches (hk : 3≤k) (a : Optimal D.A k) (n : D.numRegion t=2)
    (b : inertia (D.room t.val)=34) :
    ∃ i, 0<(D.figures i).D ∧ t ∈ D.joint i := by
  obtain ⟨i,j,d,x,y,p⟩ := D.plain_pair hk a n
  have h := D.trim_optimal hk a t
  obtain ⟨F,g⟩ := D.dock_exists (h.small j) y
  obtain ⟨L,m,w,G,c,e⟩ := D.room_at_pair hk a n x g d p
  refine ⟨i,?_,D.at_joint.mpr ⟨x,by omega⟩⟩
  by_contra! z
  have u : (D.figures i).D=0 := by omega
  have q (v) (f : L.side.pose.map v ∈ L.room) : G.f v ∈ D.room t.val := by
    rw [e,w]
    exact mem_image_of_mem F.f (List.mem_toFinset.mpr f)
  have a : Congruent L.room.toFinset (D.room t.val) := ⟨_,F,w⟩
  exact bend_table L m (fun r => c.no_forward h u (q _ r))
    (fun r => c.swap.no_forward h u (q _ r)) (a.invariant.trans b)

theorem bend_period (hk : 3≤k) (a : Optimal D.A k) (n : D.numRegion t=2)
    (b : inertia (D.room t.val)=34) : k%4=1 ∨ k%4=2 := by
  obtain ⟨i,h,_⟩ := D.bend_touches hk a n b
  by_contra w
  have y := D.no_defects hk (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1 (by omega) i
  omega

end Hex.Honey.World
