import TripodCount
import TwoLeaf
import PortCubes
import ClipPrice

/-! A two-port region has no middle block. When both ends are shared
the assignment that lights neither has zero local price. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable (D : World) {r : D.Area} {k : ℕ}

theorem two_sites (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures r).q=2) :
    D.sites r ⊆ D.tops := by
  obtain ⟨t,w,_⟩ := D.port_each true r
  have h := D.optimal_compact hk a r
  obtain ⟨F,g⟩ := D.dock_exists h w
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have e : r.val.card=(D.figures r).x+(D.figures r).y+(D.figures r).z := (D.sector r).area
  have x : r.val={F.f 0} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show F.f 0 ∈ r.val from g.pos))
    (by rw [card_singleton];omega)).symm
  obtain ⟨L,m,u⟩ := D.two_leaf (t:=t) hk a q F g
  have : L=twig := by simpa [branch2] using m
  subst L
  have b : corners 0 ⊆ verts ({(1,0),(0,1),(-1,0),(0,-1)} : Finset Pt) := by decide +kernel
  intro v l
  obtain ⟨p,y,rfl⟩ := D.atSite.mp l
  obtain ⟨d,s,dv⟩ := mem_verts.mp y
  rw [x,mem_singleton] at s
  subst d
  rw [← F.corners_image] at dv
  obtain ⟨j,jm,rfl⟩ := mem_image.mp dv
  obtain ⟨f,fl,jf⟩ := mem_verts.mp (b jm)
  have fp : F.point j ∈ corners (F.f f) := by
    rw [← F.corners_image];exact mem_image_of_mem _ jf
  have via (u : D.Gate) (v : F.f f ∈ D.room u.val) : D.lab (F.point j) ∈ D.tops :=
    (D.room_label v fp).symm ▸ u.property
  simp only [mem_insert,mem_singleton] at fl
  rcases fl with rfl|rfl|hf
  · exact via t g.left
  · exact via t g.right
  have ff : f≠0 ∧ f ∈ twig := by rcases hf with rfl|rfl <;> decide +kernel
  have p : F.f f ∈ D.branchBody r t := u.symm ▸
    mem_image_of_mem F.f (List.mem_toFinset.mpr ff.2)
  have vv : F.f f ∈ D.eyes r := (mem_union.mp (mem_sdiff.mp p).1).resolve_left
    (by rw [x,mem_singleton];exact F.ne ff.1)
  obtain ⟨w,_,o⟩ := (D.sector r).in_visible.mp vv
  exact via w (mem_filter.mp o).1

theorem all_shared_target (hk : 3≤k) (a : Optimal D.A k) (g : D.sites r ⊆ D.tops)
    (u : D.split.neighbors r ⊆ D.joint r) : D.target r ≤ 0 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  let s := D.sinksRow (D.ports false r)
  have b : D.OnSites r s := (D.in_rows.mp (D.sinks_ok (Subset.rfl : D.ports false r ⊆ _))).1
  have e : D.paySet r s=∅ := by
    apply eq_empty_of_forall_notMem
    intro x m
    obtain ⟨y,c⟩ := D.mem_paySet.mp m
    let t : D.Gate := ⟨x,g y⟩
    rcases c with v|v
    · exact D.joint_shared (u ((D.near r t).mp y)) v.1
    have f := v.1
    by_cases q : x ∈ D.ports false r
    · rw [show s x=true from decide_eq_true q] at f
      exact disjoint_left.mp (D.sep_view h true) f (D.port_sub false r q)
    rw [show s x=false from decide_eq_false q] at f
    exact q (D.atPort.mpr ⟨y,f⟩)
  have := D.pay_price hk a r s b
  simpa [e] using this

theorem fork_two_root (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (q : (D.figures r).q=2) :
    (D.forks 3).card≤2 ∧ (2≤(D.forks 3).card → D.fee r=3 ∧ (k-3)%4=3) := by
  have h := D.root_near hk a p
  have u : D.joint r ⊆ D.split.neighbors r := filter_subset ..
  have c : (D.split.neighbors r).card=2 := q
  have m := card_le_card (h.trans u)
  refine ⟨by omega,fun d => ?_⟩
  have v := card_le_card h
  have e : D.split.neighbors r ⊆ D.joint r := (eq_of_subset_of_card_le u (by omega)).symm.subset
  have := D.all_shared_target hk a (D.two_sites hk a q) e
  have := D.root_cost hk a p
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have f := D.fee_cast hk a r
  rw [gap] at f
  omega

end Hex.Honey.World
