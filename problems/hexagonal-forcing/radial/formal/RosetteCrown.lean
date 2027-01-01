import RosettePick
import RosetteStone
import OutpostUnique

/-! All three terminal placements are determined up to the reflection of the central chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat Outpost Rosette
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

variable {s : D.Gate} {c : Bool} {F : Chart c} {x y : Print}

structure Portion (r : D.Area) (t : D.Gate) (F : Chart c) (x : Print) : Prop where
  room : (Rosette.gate x).toFinset.image F.f ⊆ D.room t.val
  arms : ∀ p ∈ wings x, F.f p ∈ D.A ∧ D.Paint r t (F.f p)

theorem keep_print (h : D.Placed r t F x) : D.Portion r t F x := by
  refine ⟨?_,h.arms⟩
  intro q m
  obtain ⟨p,w,rfl⟩ := mem_image.mp m
  exact h.room p (List.mem_toFinset.mp w)

theorem turn_print (v : Rotates x y) (h : D.Portion r t F y) :
    D.Portion r t (F.comp swing.chart) x := by
  constructor
  · change (Rosette.gate x).toFinset.image (F.f ∘ swing.chart.f) ⊆ _
    rw [funext swing.action,← image_image,v.1]
    exact h.room
  intro p m
  have a : swing.map p ∈ (wings y).toFinset :=
    v.2 ▸ mem_image_of_mem _ (List.mem_toFinset.mpr m)
  change F.f (swing.chart.f p) ∈ D.A ∧ D.Paint r t (F.f (swing.chart.f p))
  rw [swing.action]
  exact h.arms _ (List.mem_toFinset.mp a)

def OpenFrame (r : D.Area) (t u s : D.Gate) (F : Chart c) (x : Print) :=
  D.clip r=cells4x1.toFinset.image F.f ∧
  ((D.Portion r t F Rosette.left ∧ D.Portion r u F Rosette.right) ∨
   (D.Portion r u F Rosette.left ∧ D.Portion r t F Rosette.right)) ∧
  D.Portion r s F x

theorem turn_frame (v : D.OpenFrame r t u s F Rosette.bottom) :
    D.OpenFrame r t u s (F.comp swing.chart) Rosette.top := by
  refine ⟨?_,?_,D.turn_print swing_n v.2.2⟩
  · change D.clip r=cells4x1.toFinset.image (F.f ∘ swing.chart.f)
    rw [funext swing.action,← image_image,swing_center]
    exact v.1
  rcases v.2.1 with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨D.turn_print swing_w b,D.turn_print swing_e a⟩
  exact .inl ⟨D.turn_print swing_w b,D.turn_print swing_e a⟩

theorem find_frame (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (e : D.forks 3={t,u}) (n : t≠u)
    (f : s ∈ D.joint r) (i : s≠t) (j : s≠u) :
    ∃ c, ∃ F : Chart c, D.OpenFrame r t u s F Rosette.top := by
  have d := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at d
  have := p.pos
  have := p.size
  obtain ⟨B,b,_,F,w⟩ := D.matched_loose hk a p.size (by omega) (by decide) loose2 gridRun4
  have h := D.optimal_compact hk a r
  have plan (q) (l : q ∈ D.forks 3) :
      ∃ x ∈ placings B Rosette.long, D.Placed r q F x :=
    D.print_at h (D.at_joint.mp (D.root_near hk a p.pos l)).1 w
      (fun _ => D.two_badge hk a p l)
  obtain ⟨x,l,m⟩ := plan t (by rw [e];simp)
  obtain ⟨y,g,v⟩ := plan u (by rw [e];simp)
  obtain ⟨z,o,c⟩ := D.print_at h (D.at_joint.mp f).1 w
    (fun _ => D.one_badge hk a p (D.pair_away hk a e i j f))
  obtain ⟨rfl,u',v'⟩ := Rosette.forced (classification _ b) l g o
    (D.print_gap n m v) (D.print_gap i.symm m c) (D.print_gap j.symm v c)
  have frame : D.OpenFrame r t u s F z := by
    refine ⟨w,?_,D.keep_print c⟩
    rcases u' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨D.keep_print m,D.keep_print v⟩
    exact .inr ⟨D.keep_print v,D.keep_print m⟩
  rcases v' with rfl|rfl
  · exact ⟨_,_,frame⟩
  exact ⟨_,_,D.turn_frame frame⟩

end World
end Hex.Honey
