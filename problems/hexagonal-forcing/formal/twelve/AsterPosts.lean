import FourPosts

/-! Move a specified socket of the four-port hub to post A, retaining a display at every socket. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 30000000

namespace Grow

def all_entries (L : List Seat) := ∀ u ∈ L,
  axial.any (fun g => starFits L g && markFit postA u g)=true
instance (L : List Seat) : Decidable (all_entries L) := by unfold all_entries; infer_instance

theorem mark_orders :
    all_entries (Lanes.lane 0 0 rim4_0) ∧
    all_entries (Lanes.lane 0 1 rim4_0) ∧
    all_entries (Lanes.lane 1 0 rim4_0) := by decide +kernel

end Grow
open Grow
namespace World
variable (D : World) {j : D.Area} {c : Bool} {k : ℕ}

def MarkedPosts (j : D.Area) (u : D.Gate) : Prop :=
  ∃ (d : Bool) (F : Chart d), D.clip j=hubCells.toFinset.image F.f ∧ D.Display j u F postA ∧
    ∀ s ∈ starSites, ∃ t ∈ D.split.neighbors j, D.Display j t F s

theorem marked_by_phase (F : Chart c) {L : List Seat} {u : D.Gate} (t : u ∈ D.split.neighbors j)
    (h : (D.sector j).Compact) (e : D.bare j=([(0,0)] : List Pt).toFinset.image F.f)
    (r : (D.sector j).Assembly F L) (v : all_entries L) :
    D.MarkedPosts j u := by
  obtain ⟨pick,_,y,d⟩ := id r
  have z : pick ⟨u,t⟩ ∈ L := List.mem_toFinset.mp (by rw [d];exact mem_image_of_mem _ (mem_univ _))
  obtain ⟨g,_,o⟩ := List.any_eq_true.mp (v _ z)
  obtain ⟨o,at_a⟩ := Bool.and_eq_true_iff.mp o
  obtain ⟨p,w⟩ := Bool.and_eq_true_iff.mp o
  have m : D.clip j=(Seat.model [(0,0)] L).toFinset.image F.f :=
    (D.sector j).cells_of_model F h e r
  refine ⟨_,F.comp g.chart,?_,D.show_move (D.show_seat (y ⟨u,t⟩)) at_a,?_⟩
  · change D.clip j=hubCells.toFinset.image (F.f ∘ g.chart.f)
    rw [m,← same_iff.mp p,map_list,image_image,funext g.action]
  intro s a
  obtain ⟨u,z,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp w _ a)
  obtain ⟨t,_,rfl⟩ := mem_image.mp (show u ∈ univ.image pick by
    rw [← d];exact List.mem_toFinset.mpr z)
  exact ⟨t.val,t.property,D.show_move (D.show_seat (y t)) b⟩

theorem with_entry (hk : 3 ≤ k) (a : Optimal D.A k) (m : j ∈ D.hubs) {u : D.Gate} (t : u ∈ D.split.neighbors j) :
    D.MarkedPosts j u := by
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
  · exact D.marked_by_phase F t h e l mark_orders.1
  · exact D.marked_by_phase F t h e l mark_orders.2.1
  exact D.marked_by_phase F t h e l mark_orders.2.2

end World

end Hex.Honey
