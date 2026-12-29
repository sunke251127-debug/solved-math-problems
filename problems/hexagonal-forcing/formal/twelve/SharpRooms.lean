import NewFences
import HallNear

/-! Orient a binary terminal from a zero-defect incident region. Orient a ternary terminal from its unique positive-defect region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {F : Chart (D.hue t.val)}

theorem room_at_fork (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (m : t ∈ D.forks 3) (b : D.Dock r t F) :
    ∃ R ∈ usableTripods, D.room t.val=R.room.toFinset.image F.f ∧
      (∃ i G, D.Dock i t G ∧ G.f=F.f ∘ R.west.pose.map) ∧
      (∃ j G, D.Dock j t G ∧ G.f=F.f ∘ R.east.pose.map) := by
  have h := D.trim_optimal hk a t
  obtain ⟨i,j,ni,nj,n,mi,mj,xi,xj⟩ := D.elbow_pair hk a p m
  obtain ⟨R,d,y,⟨G,g,e⟩,K,c,o⟩ :=
    D.tripod_layout germSteps h ((D.at_fork 3).mp m) b ni nj n mi mj xi xj
  have x := D.occupies_fence h xi b ni n y g e c o
  have u := D.occupies_fence h xj b nj n.symm y c o g e
  refine ⟨R,?_,y,⟨_,_,g,e⟩,_,_,c,o⟩
  exact not_crowded (P:=fun x => F.f x ∈ D.branchBody i t)
    (Q:=fun x => F.f x ∈ D.branchBody j t) d x u
    (fun _ _ s t => skip_by_chart (G:=F) (D.body_separated n mi mj _ s _ t))

def usableBridges := bridges.filter (fun L =>
  decide ((2,-1) ∉ L.room ∧ (-1,2) ∉ L.room))

theorem prune_bridges : usableBridges.length=6 := by decide +kernel

theorem room_at_pair (hk : 3≤k) (a : Optimal D.A k) (d : D.numRegion t=2)
    (m : t ∈ D.split.neighbors i) (r : D.Dock j t F) (n : i≠j)
    (p : (D.figures j).D=0) :
    ∃ L ∈ usableBridges, D.room t.val=L.room.toFinset.image F.f ∧
      ∃ G, D.Dock i t G ∧ G.f=F.f ∘ L.side.pose.map := by
  have h := D.trim_optimal hk a t
  obtain ⟨L,g,y,u⟩ := D.shared_layout h d n m r
  refine ⟨L,List.mem_filter.mpr ⟨g,decide_eq_true ?_⟩,y,u⟩
  have q (x) (f : x ∈ L.room) : F.f x ∈ D.room t.val :=
    y.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr f)
  exact ⟨fun v => r.no_forward h p (q _ v),fun v => r.swap.no_forward h p (q _ v)⟩

end Hex.Honey.World
