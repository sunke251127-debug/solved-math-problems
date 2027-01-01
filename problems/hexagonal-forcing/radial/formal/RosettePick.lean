import RosetteInk
import RosetteTable
import OutpostGate

/-! A placement joins the mask used for non-contact to every cell carried by the badge. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat Outpost Rosette
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

variable {c : Bool} {F : Chart c} {B : List Pt} {K : List Badge} {x y : Print}

structure Placed (r : D.Area) (t : D.Gate) (F : Chart c) (x : Print) : Prop where
  ink : ∀ p ∈ pencil x, D.Paint r t (F.f p)
  room : ∀ p ∈ Rosette.gate x, F.f p ∈ D.room t.val
  arms : ∀ p ∈ wings x, F.f p ∈ D.A ∧ D.Paint r t (F.f p)

theorem print_at (h : (D.sector r).Compact) (w : t ∈ D.split.neighbors r)
    (e : D.clip r=B.toFinset.image F.f)
    (f : ∀ G, D.Dock r t G → ∃ S ∈ K, D.Worn r t G S) :
    ∃ x ∈ placings B K, D.Placed r t F x := by
  obtain ⟨s,G,g,v⟩ := D.dock_relative h w F
  obtain ⟨n,b,y,z,z'⟩ := D.real_ear h e g v
  obtain ⟨S,u,j,a,d⟩ := f G g
  have l : past3 B s S.hint=true := by
    refine List.all_eq_true.mpr (fun x m => List.all_eq_true.mpr (fun q k => ?_))
    have t := (j _ m).2 (F.f q) (y q k)
    rw [v,Function.comp_apply] at t
    exact skip_by_chart (G:=F) t
  refine ⟨(s,S),placing n b u l,?_,?_,?_⟩
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact D.paint_room w z
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    have q := (j p i).1
    rwa [v,Function.comp_apply] at q
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact z
    rcases List.mem_cons.mp m with rfl|m
    · exact z'
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    have q := a p i
    rwa [v,Function.comp_apply] at q
  intro x m
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  have q := d p i
  rwa [v,Function.comp_apply] at q

theorem print_gap (n : t≠u) (a : D.Placed r t F x) (b : D.Placed r u F y) :
    Outpost.apart (pencil x) (pencil y)=true :=
  D.chosen_gap n a.ink b.ink

end World
end Hex.Honey
