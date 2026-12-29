import HubShapes

/-! All four socket positions on a single canonical hub, without distinguishing a pair. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow

def south4 : Seat := ((0,-1),4)
def starSites := [postA,postB,postC,south4]
def starFits (L : List Seat) (g : Pose) : Bool :=
  aligned hubCells (Seat.model [(0,0)] L) g &&
    starSites.all (fun s => L.any (fun t => markFit s t g))

set_option maxHeartbeats 6000000 in
theorem star_orders :
    axial.any (starFits (Lanes.lane 0 0 rim4_0))=true ∧
    axial.any (starFits (Lanes.lane 0 1 rim4_0))=true ∧
    axial.any (starFits (Lanes.lane 1 0 rim4_0))=true := by decide +kernel

end Grow
open Grow

namespace World
variable (D : World) {j : D.Area} {c : Bool}

def FourPosts (j : D.Area) : Prop :=
  ∃ (d : Bool) (F : Chart d), D.clip j=hubCells.toFinset.image F.f ∧
    ∀ s ∈ starSites, ∃ t ∈ D.split.neighbors j, D.Display j t F s

theorem four_by_phase (F : Chart c) {L : List Seat}
    (h : (D.sector j).Compact) (e : D.bare j=([(0,0)] : List Pt).toFinset.image F.f)
    (r : (D.sector j).Assembly F L) (v : axial.any (starFits L)=true) :
    D.FourPosts j := by
  obtain ⟨g,_,o⟩ := List.any_eq_true.mp v
  obtain ⟨p,w⟩ := Bool.and_eq_true_iff.mp o
  have m : D.clip j=(Seat.model [(0,0)] L).toFinset.image F.f :=
    (D.sector j).cells_of_model F h e r
  refine ⟨_,F.comp g.chart,?_,?_⟩
  · change D.clip j=hubCells.toFinset.image (F.f ∘ g.chart.f)
    rw [m,← same_iff.mp p,map_list,image_image,funext g.action]
  intro s a
  obtain ⟨u,z,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp w _ a)
  obtain ⟨pick,_,y,d⟩ := r
  obtain ⟨t,_,rfl⟩ := mem_image.mp (show u ∈ univ.image pick by
    rw [← d];exact List.mem_toFinset.mpr z)
  exact ⟨t.val,t.property,D.show_move (D.show_seat (y t)) b⟩

theorem full_hub (hk : 3 ≤ k) (a : Optimal D.A k) (m : j ∈ D.hubs) :
    D.FourPosts j := by
  obtain ⟨q,d⟩ := D.atHub.mp m
  have h := D.optimal_compact hk a j
  have r := D.region_list hk a.2.2.1 a.2.2.2 j
  unfold Region.listed at r
  have z : (D.sector j).core.card=1 := ((D.sector j).bare_card h).trans
    (show (D.figures j).z=1 by omega)
  obtain ⟨B,g,c,F,e⟩ := Grow.sector _ level1 h d z
  rw [pool1,List.mem_singleton] at g
  subst B
  rcases ((D.sector j).arranged F h d e q checked4_0).2 with l|l|l
  · exact D.four_by_phase F h e l star_orders.1
  · exact D.four_by_phase F h e l star_orders.2.1
  exact D.four_by_phase F h e l star_orders.2.2

end World

end Hex.Honey
