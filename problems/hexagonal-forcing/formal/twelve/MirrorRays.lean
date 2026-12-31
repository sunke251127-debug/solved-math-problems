import GridAxis
import MirrorFixed
import Wings

/-! Every cell lying on one of the three axes belongs to the central area. Thus a neighbouring patch must miss all three lines. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {x y : Pt} {D}

theorem Mirror.fixed_here (q : D.Mirror) (hk : 3≤k) (a : Optimal D.A k)
    (r : q.areaMap i=i) (m : y ∈ D.A) (f : q.g.map y=y) : y ∈ i.val := by
  rcases D.cell_split m with ⟨j,z⟩|⟨t,z⟩
  · exact q.unique_area hk a r (q.area_of_cell z f) ▸ z
  exact (q.no_fixed_room hk a z f).elim

namespace ThirdTurn

theorem rays (p : D.ThirdTurn) (q : D.Mirror) (hk : 3≤k) (a : Optimal D.A k)
    (b : p.areaMap i=i) (r : q.areaMap i=i) (m : y ∈ D.A) (op : p.g.map x=x)
    (v : OnRay (y-x)) : y ∈ i.val := by
  have h : D.A=D.A.image p.g.map := by rw [← funext p.g.action];exact p.keep
  have w : D.A=D.A.image q.g.map := by rw [← funext q.g.action];exact q.keep
  have eq := p.area i
  rw [b,funext p.g.action] at eq
  have up (z) (t : z ∈ D.A) : p.g.map z ∈ D.A := by
    rw [h]
    exact mem_image_of_mem _ t
  have down (z) (t : p.g.map z ∈ i.val) : z ∈ i.val := by
    rw [eq] at t
    obtain ⟨w,v,e⟩ := mem_image.mp t
    exact p.g.injective e ▸ v
  have u := bary_fixed (card_pos.mpr ⟨y,m⟩) (p.turn.bary_zero h op) w
  rcases v.orbit p.turn q.reverse q.colour op u with d|d|d
  · exact q.fixed_here hk a r m d
  · exact down _ (q.fixed_here hk a r (up _ m) d)
  exact down _ (down _ (q.fixed_here hk a r (up _ (up _ m)) d))

theorem wing_misses (p : D.ThirdTurn) (q : D.Mirror) (hk : 3≤k) (a : Optimal D.A k)
    (b : p.areaMap i=i) (r : q.areaMap i=i) (m : t ∈ D.split.neighbors j)
    (l : t ∈ D.split.neighbors i) (n : j ≠ i) (f : p.g.map x=x)
    (c : y ∈ D.wing i j t) : ¬OnRay (y-x) := by
  intro z
  have u : y ∈ D.A := by
    rcases mem_union.mp c with d|d
    · rcases mem_union.mp (mem_sdiff.mp d).1 with e|e
      · exact D.area_sub j e
      obtain ⟨t',_,v⟩ := (D.sector j).in_visible.mp e
      exact D.room_sub _ (mem_filter.mp v).1
    exact D.room_sub _ (mem_sdiff.mp d).1
  exact disjoint_left.mp (D.wing_disjoint n m l) (mem_union_left _ (p.rays q hk a b r u f z)) c

end ThirdTurn

end Hex.Honey.World
