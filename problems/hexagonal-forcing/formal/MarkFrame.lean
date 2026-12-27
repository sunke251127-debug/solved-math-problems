import WingMove
import SmallTrees

/-! A marked hub chart can be used as the reference frame for either
of its two attachments. The chart may reflect the contact. -/
namespace Hex.Honey
open Finset
namespace Grow
def markFit (p s : Seat) (g : Pose) : Bool :=
  decide (g.map p.1=s.1) && aligned (Seat.cap p) (Seat.cap s) g
end Grow

namespace World
open Grow Seat
open scoped Classical
variable (D : World) {i j : D.Area} {t : D.Gate} {c : Bool} {F : Chart c}
    {p s : Seat} {g : Pose}

def Display (j : D.Area) (t : D.Gate) {c : Bool} (F : Chart c) (s : Seat) : Prop :=
  F.f s.1 ∈ contact j.val (D.room t.val) ∧
  (D.sector j).sight t=(Seat.cap s).toFinset.image F.f

theorem show_seat (u : (D.sector j).Placed F t s) : D.Display j t F s := by
  refine ⟨(D.sector j).tag_eq.mpr ⟨u.1,u.2.1⟩,?_⟩
  rw [Seat.cap_set,image_insert,image_singleton,u.2.2.1]

theorem show_move (v : D.Display j t F s) (m : markFit p s g=true) :
    D.Display j t (F.comp g.chart) p := by
  obtain ⟨z,e⟩ := Bool.and_eq_true_iff.mp m
  have b : g.map p.1=s.1 := of_decide_eq_true z
  refine ⟨?_,?_⟩
  · change F.f (g.chart.f p.1) ∈ _
    rw [g.action,b]
    exact v.1
  change (D.sector j).sight t=(Seat.cap p).toFinset.image (F.f ∘ g.chart.f)
  rw [v.2,← same_iff.mp e,map_list,image_image,funext g.action]

theorem show_dock (h : (D.sector j).Compact) (a : t ∈ D.split.neighbors j)
    (v : D.Display j t F s) :
    ∃ G, D.Dock j t G ∧ G.f=F.f ∘ s.pose.map := by
  obtain ⟨G,d⟩ := D.dock_exists h a
  have z : G.f 0=F.f s.1 :=
    (D.sector j).unique_touch h ((D.sector j).tag_eq.mpr ⟨d.pos,d.tag⟩) v.1
  have e := (d.two_cells h).trans v.2
  rw [Seat.cap_set,image_insert,image_singleton] at e
  have x : G.f (1,0)=F.f (lo s) ∨ G.f (1,0)=F.f (hi s) := by
    have w : G.f (1,0) ∈ ({F.f (lo s),F.f (hi s)} : Finset Pt) := e ▸ mem_insert_self ..
    simpa using w
  have y : G.f (0,1)=F.f (lo s) ∨ G.f (0,1)=F.f (hi s) := by
    have w : G.f (0,1) ∈ ({F.f (lo s),F.f (hi s)} : Finset Pt) := by rw [← e];simp
    simpa using w
  have n := G.ne (show ((1,0) : Pt) ≠ (0,1) by decide)
  have fit (H : Chart (D.hue t.val)) (a : H.f 0=F.f s.1)
      (r : H.f (1,0)=F.f (lo s)) (u : H.f (0,1)=F.f (hi s)) : H.f=F.f ∘ s.pose.map := by
    let P := F.comp s.pose.chart
    have k : P.f=F.f ∘ s.pose.map := congrArg (Function.comp F.f) (funext s.pose.action)
    exact (H.three P (by rw [k,Function.comp_apply,Seat.home,a])
      (by rw [k,Function.comp_apply,Seat.first_ray,r])
      (by rw [k,Function.comp_apply,Seat.second_ray,u])).trans k
  rcases x with x|x
  · exact ⟨_,d,fit G z x (y.resolve_left (fun w => n (x.trans w.symm)))⟩
  exact ⟨_,d.swap,fit G.swap z (y.resolve_right (fun w => n (x.trans w.symm))) x⟩

theorem wing_in_frame {S W : Stock} (h : D.Trim t) (m : D.JoinAt j i t)
    (v : D.Display j t F s) (b : D.BranchList i t S) (w : TailList S W) :
    ∃ Z ∈ W, D.wing j i t=(turned s Z).toFinset.image F.f := by
  obtain ⟨G,r,e⟩ := D.show_dock (h.small j) m.parent v
  obtain ⟨Z,u,f⟩ := D.wing_placed h m.count m.sep m.near r b w
  exact ⟨Z,u,by rw [f,e,turned,map_list,image_image]⟩

end World
end Hex.Honey