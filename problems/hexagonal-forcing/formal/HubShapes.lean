import MarkFrame
import Rings4
import Growth4

/-! Ordered, oppositely coloured contacts on the four-port hub.
The three rim phases reduce to two placements under the full
isometry group. The first contact stays distinguished. -/
namespace Hex.Honey
open Finset
namespace Grow
open Seat

def postA : Seat := ((-1,0),2)
def postB : Seat := ((1,0),5)
def postC : Seat := ((0,1),1)
def hubCells := model [(0,0)] [postA,((0,-1),4),postB,postC]

def axial : List Pose :=
  (List.finRange 6).flatMap fun d => [⟨0,d,false⟩,⟨0,d,true⟩]

def hubFits (L : List Seat) (s t : Seat) (g : Pose) : Bool :=
  markFit postA s g && (markFit postB t g || markFit postC t g) &&
    aligned hubCells (model [(0,0)] L) g

def hubTest (L : List Seat) : Bool :=
  L.all fun s => L.all fun t =>
    decide (tint s.2=tint t.2) || axial.any (hubFits L s t)

set_option maxHeartbeats 3000000 in
theorem hub_orders :
    hubTest (Lanes.lane 0 0 rim4_0)=true ∧
    hubTest (Lanes.lane 0 1 rim4_0)=true ∧
    hubTest (Lanes.lane 1 0 rim4_0)=true := by decide +kernel

theorem read_hub_order {L : List Seat} {s t : Seat} (v : hubTest L=true)
    (x : s ∈ L) (y : t ∈ L) (u : tint s.2 ≠ tint t.2) :
    ∃ p g, (p=postB ∨ p=postC) ∧ markFit postA s g=true ∧ markFit p t g=true ∧
      aligned hubCells (model [(0,0)] L) g=true := by
  have a := Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ x) _ y)
  obtain ⟨g,_,b⟩ := List.any_eq_true.mp (a.resolve_left (fun n => u (of_decide_eq_true n)))
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨e,z⟩ := Bool.and_eq_true_iff.mp l
  rcases Bool.or_eq_true_iff.mp z with d|d
  · exact ⟨_,_,.inl rfl,e,d,r⟩
  exact ⟨_,_,.inr rfl,e,d,r⟩
end Grow

namespace World
open Grow
open scoped Classical
variable (D : World) {j : D.Area} {t u : D.Gate} {c : Bool} {k : ℕ}

def HubForm (j : D.Area) (t u : D.Gate) : Prop :=
  ∃ (p : Seat) (c : Bool) (F : Chart c), (p=postB ∨ p=postC) ∧
    D.clip j=hubCells.toFinset.image F.f ∧ D.Display j t F postA ∧ D.Display j u F p

theorem hub_by_phase (F : Chart c) {L : List Seat}
    (h : (D.sector j).Compact) (a : t ∈ D.split.neighbors j) (b : u ∈ D.split.neighbors j)
    (n : D.hue t.val ≠ D.hue u.val) (e : D.bare j=([(0,0)] : List Pt).toFinset.image F.f)
    (r : (D.sector j).Assembly F L) (v : hubTest L=true) : D.HubForm j t u := by
  have m : D.clip j=(Seat.model [(0,0)] L).toFinset.image F.f :=
    (D.sector j).cells_of_model F h e r
  obtain ⟨pick,_,y,d⟩ := r
  let x : (D.sector j).near := ⟨t,a⟩
  let w : (D.sector j).near := ⟨u,b⟩
  have ok (s) : pick s ∈ L := List.mem_toFinset.mp (d.symm ▸ mem_image_of_mem _ (mem_univ s))
  have z : tint (pick x).2 ≠ tint (pick w).2 := by
    intro l
    have g := (y x).2.2.2
    have f := (y w).2.2.2
    rw [F.shade,l,← F.shade,f] at g
    exact n ((show ∀ x y : Bool, (!x)=(!y) → x=y by decide) _ _ g.symm)
  obtain ⟨p,g,o,r,l,i⟩ := read_hub_order v (ok x) (ok w) z
  refine ⟨p,_,F.comp g.chart,o,?_,D.show_move (D.show_seat (y x)) r,
    D.show_move (D.show_seat (y w)) l⟩
  change D.clip j=hubCells.toFinset.image (F.f ∘ g.chart.f)
  rw [m,← same_iff.mp i,map_list,image_image,funext g.action]

theorem hub_form (hk : 3 ≤ k) (a : Optimal D.A k)
    (m : j ∈ D.hubs) (x : t ∈ D.split.neighbors j) (w : u ∈ D.split.neighbors j)
    (n : D.hue t.val ≠ D.hue u.val) : D.HubForm j t u := by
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
  · exact D.hub_by_phase F h x w n e l hub_orders.1
  · exact D.hub_by_phase F h x w n e l hub_orders.2.1
  exact D.hub_by_phase F h x w n e l hub_orders.2.2
end World
end Hex.Honey