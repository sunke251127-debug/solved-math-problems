import OutpostArm
import OutpostTable

/-! An active terminal realizes a marked choice in the clipped chart. Distinct terminals have separated choices, including their visible cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
open Outpost
variable {c : Bool} {F : Chart c} {B : List Pt} {K : Stock}

def Chosen (r : D.Area) (t : D.Gate) (F : Chart c) (B : List Pt) (K : Stock) : Prop :=
  ∃ S ∈ marks B K, ∀ x ∈ S, D.Paint r t (F.f x)

theorem choose_ink (h : (D.sector r).Compact) (w : t ∈ D.split.neighbors r)
    (e : D.clip r=B.toFinset.image F.f)
    (f : ∀ G, D.Dock r t G → ∃ S ∈ K, ∀ x ∈ S, D.Inked r t (G.f x)) :
    D.Chosen r t F B K := by
  obtain ⟨s,G,g,v⟩ := D.dock_relative h w F
  obtain ⟨n,b,y,z,_⟩ := D.real_ear h e g v
  obtain ⟨S,u,j⟩ := f G g
  have d : past3 B s S=true := by
    refine List.all_eq_true.mpr (fun x a => List.all_eq_true.mpr (fun q l => ?_))
    have t := (j _ a).2 (F.f q) (y q l)
    rw [v,Function.comp_apply] at t
    exact skip_by_chart (G:=F) t
  refine ⟨strokes s S,mark_mem n b u d,?_⟩
  intro x l
  rcases List.mem_cons.mp l with rfl|l
  · exact D.paint_room w z
  obtain ⟨p,a,rfl⟩ := List.mem_map.mp l
  have x := (j p a).1
  rwa [v,Function.comp_apply] at x

theorem chosen_gap {S T : List Pt} (n : t≠u)
    (v : ∀ x ∈ S, D.Paint r t (F.f x)) (w : ∀ x ∈ T, D.Paint r u (F.f x)) :
    Outpost.apart S T=true :=
  List.all_eq_true.mpr fun x m => List.all_eq_true.mpr fun y l =>
    skip_by_chart (G:=F) (D.paint_gap n (v x m) (w y l))

theorem exclude_four {s v : D.Gate} (d : banned B)
    (f : D.Chosen r t F B threes) (g : D.Chosen r u F B threes)
    (h : D.Chosen r s F B twins) (l : D.Chosen r v F B twins)
    (n : t≠u) (i : t≠s) (j : u≠s) (x : t≠v) (y : u≠v) (z : s≠v) : False := by
  obtain ⟨_,b,m⟩ := f
  obtain ⟨_,q,o⟩ := g
  obtain ⟨_,a,r⟩ := h
  obtain ⟨_,c,e⟩ := l
  have v := fits_of b q a c (D.chosen_gap n m o) (D.chosen_gap i m r)
    (D.chosen_gap j o r) (D.chosen_gap x m e) (D.chosen_gap y o e) (D.chosen_gap z r e)
  unfold banned at d
  rw [d] at v
  contradiction

end World
end Hex.Honey
