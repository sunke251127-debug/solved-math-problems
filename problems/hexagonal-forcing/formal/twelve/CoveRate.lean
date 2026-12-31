import CoveBoard
import CoveSocket

/-! Marking an exit removes at most one of the twelve private dominoes. Prices and the remaining eleven dominoes are transported together. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores
variable {C : List Seat}

theorem Buds.one (h : Buds D D.toFinset (n+1) C) (i : s ∈ C) :
    Yield D.toFinset (D.toFinset \ cap s) 2 n := by
  have a : cap s ∈ caps C := List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,i,rfl⟩)
  refine ⟨(caps C).erase (cap s),by rw [card_erase_of_mem a];have := h.1;omega,?_⟩
  intro S v
  obtain ⟨d,x⟩ := mem_erase.mp v
  obtain ⟨r,u⟩ := h.side x
  exact ⟨r,fun y z => mem_sdiff.mpr ⟨u z,h.2.2.2 _ x _ a d _ z⟩⟩

structure Rated (D : List Pt) : Prop where
  price : ResetCost basePair.toFinset D.toFinset true 6
  attached : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset 2 11

theorem Rated.at_exit (p : ResetCost (cap s) (D.toFinset \ cap s) b 6)
    (w : Buds D D.toFinset 12 C) (i : s ∈ C) (g : Pose) (r : Bool)
    (v : fitsTest D s E g r=true)
    (c : recolour (!tint g.turn) b=true)
    (u : basePair.toFinset.image g.map=cap s) : Rated E := by
  have l : aligned E (without D (Seat.cap s)) g=true := (Bool.and_eq_true_iff.mp v).2
  refine ⟨p.normal _ c u l,?_⟩
  have m : cap s ⊆ D.toFinset := (w.2.2.1 s i).2
  have j := same_iff.mp l
  rw [map_list,without_set] at j
  have a : (basePair.toFinset ∪ E.toFinset).image g.map=D.toFinset := by
    rw [image_union,u,j]
    exact union_sdiff_of_subset m
  rw [← funext g.action] at a j
  have h := (w.one (n:=11) i).move g.chart.inverse
  change Yield (D.toFinset.image _) ((D.toFinset \ (Seat.cap s).toFinset).image _) 2 11 at h
  rw [← j,← a,g.chart.unimage,g.chart.unimage] at h
  exact h

theorem Rated.turn (h : Rated D) (s : Seat) :
    Yield (cap s ∪ (turned s D).toFinset) (turned s D).toFinset 2 11 := by
  have y := h.attached.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [image_union,funext s.pose.action,← map_list,← map_list,d] at y
  exact y

end Grow.Saddle.Gauge

end Hex.Honey
