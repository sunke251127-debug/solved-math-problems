import TrinePattern
import TernaryGate
import Wings

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow
variable {F : Chart (D.hue t.val)} {p : Pt}

/-- One corner is enough to recover a terminal from a marked cell. -/
noncomputable def pointer3 (r : D.Area) (p : Pt) : D.Block :=
  D.route r (D.lab (Honey.corner p 0))

structure PointsTo (r : D.Area) (t : D.Gate) (p : Pt) : Prop where
  dest : D.pointer3 r p=t.val
  clear : ∀ q ∈ D.branchBody r t, ¬(p=q ∨ Adj p q)

theorem points_arm (n : i≠r) (m : t ∈ D.split.neighbors i)
    (w : t ∈ D.split.neighbors r) (x : p ∈ D.branchBody i t) :
    D.PointsTo r t p := by
  refine ⟨?_,(D.body_separated n m w) _ x⟩
  have b := D.body_label x (has_corner p 0)
  have e := (D.retract r (fun v => decide (v=t.val))).2 i n _ b _ ((D.near ..).mpr m)
  change decide (D.pointer3 r p=t.val)=decide (D.route r t.val=t.val) at e
  rw [D.route_self ((D.near ..).mpr w)] at e
  simpa using e

theorem points_end (w : t ∈ D.split.neighbors r)
    (x : p ∈ D.room t.val \ (D.sector r).sight t) : D.PointsTo r t p := by
  refine ⟨?_,D.body_back.symm _ x⟩
  unfold pointer3
  rw [D.room_label (t:=t) (mem_sdiff.mp x).1 (has_corner p 0)]
  exact D.route_self ((D.near ..).mpr w)

theorem dock_home (g : D.Dock i t F) : F.f 0 ∈ D.branchBody i t :=
  mem_sdiff.mpr ⟨mem_union_left _ g.pos,fun v => disjoint_left.mp (D.diff i t)
    g.pos (mem_filter.mp v).1⟩

theorem dock_remote (h : D.Trim t) (g : D.Dock i t F)
    {x : Pt} (v : F.f x ∈ D.seen i) (e : ¬Adj (0,0) x) :
    F.f x ∈ D.branchBody i t := by
  refine mem_sdiff.mpr ⟨?_,fun y => D.sight_at (h.small i) g.pos g.pair.touch v
      (F.no_adj e) (mem_filter.mp y).1⟩
  exact (mem_union.mp v).elim (fun b => mem_union_left _ ((D.sector i).csub b))
    (mem_union_right _)

theorem through_seat {s : Seat} {G : Chart (D.hue t.val)}
    (g : D.Dock i t G) (e : G.f=F.f ∘ s.pose.map) :
    F.f s.1 ∈ D.branchBody i t ∧ F.f s.1 ∈ D.rest := by
  have z : G.f 0=F.f s.1 := by rw [e,Function.comp_apply,Seat.home]
  rw [← z]
  exact ⟨D.dock_home g,zone_sub i g.pos⟩

theorem skip_by_chart {c : Bool} {G : Chart c} {p q : Pt}
    (v : ¬(G.f p=G.f q ∨ Adj (G.f p) (G.f q))) : skip3 p q=true :=
  decide_eq_true ⟨fun e => v (.inl (congrArg G.f e)),fun a => v (.inr (G.adj a))⟩

end Hex.Honey.World
