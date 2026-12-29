import TrineMotionRule
import SameOrbit
import BoxTail

/-! Two equal-length tails fit on opposite sides of a mirror or half-turn, with no contact between the new arms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open FourArms ThreeArms
variable {x y z : ℤ} {X : Finset Pt}

def paired (g : Pose) (U : Finset Pt) : List Opening :=
  [(U,true),(U.image g.map,tint g.turn)]

structure Tracks (g : Pose) (x y z : ℤ) : Prop where
  legal : g.mirror=true ∨ IsHalfTurn g
  start : 1≤x
  range : z+4≤x+2*y
  clear : ∀ {X n}, Tail x y z X n → Apart X (X.image g.map)

theorem tracks_preserve (a : 1≤x) (b : z+4≤x+2*y) :
    Tracks (keepPose (z+2)) x y z := by
  refine ⟨.inl rfl,a,b,fun v => across_gap ?_⟩
  simpa only [add_sub_cancel_right] using v.space

theorem tracks_exchange (a : 1≤x) (b : z+4≤x+2*y) :
    Tracks leftPose x y z := ⟨.inl rfl,a,b,fun v => v.space.pair⟩

theorem tracks_turn (a : 1≤x) (b : z+4≤x+2*y) (c : IsHalfTurn g)
    (d : g.center.1+g.center.2≤2*(x+y)+2) : Tracks g x y z := by
  refine ⟨.inr c,a,b,?_⟩
  intro X n u p m q w r
  obtain ⟨t,h,rfl⟩ := mem_image.mp w
  have := u.line p m
  have := u.line t h
  have y := gap (r.imp Eq.symm Adj.symm)
  rw [c.point,Prod.fst_sub,Prod.snd_sub] at y
  omega

theorem Tracks.motion (p : Tracks g x y z) (w : A.image g.map=A) :
    Motion A g.mirror (!tint g.turn) := by
  rcases p.legal with f|f
  · rw [Motion,if_pos f]
    exact ⟨g,f,rfl,w.symm⟩
  rw [Motion,if_neg (by rw [f.1];decide)]
  exact ⟨f.switch,g,f,w.symm⟩

theorem Tracks.whole (p : Tracks g x y z) (w : A.image g.map=A) (h : 0<A.card)
    (X : Finset Pt) : Motion (A ∪ X ∪ X.image g.map) g.mirror (!tint g.turn) := by
  have i : Function.Involutive g.chart.f :=
    p.legal.elim (fun f => g.mirror_square f h w.symm) IsHalfTurn.twice
  rw [funext g.action] at i
  apply p.motion
  rw [image_union,image_union,w,image_image,show g.map ∘ g.map=id from funext i,image_id]
  ac_rfl

end Ternary

end Hex.Honey
