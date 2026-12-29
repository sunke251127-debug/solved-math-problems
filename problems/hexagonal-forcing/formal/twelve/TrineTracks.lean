import TwinTracks
import FarPivot

/-! Extend a symmetric seed with two opposite sockets. Each step adds seventy cells, increases the forcing number by eight and keeps a certified ternary terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open FourArms
variable {x y z : ℤ} {S : Finset Pt} {j : ℕ}

def Reached (k : ℕ) (m s : Bool) :=
  ∃ A, Optimal A k ∧ HasTriple A ∧ Motion A m s

structure Launch (A S : Finset Pt) (g : Pose) (x y z : ℤ) (k : ℕ) : Prop where
  init : Optimal A k
  price : MultiCredit A (paired g (socket x y)) k ((35*k-14)/4)
  pin : SupportedPivot A S true 1
  size : S.card=6
  sym : A.image g.map=A
  a : Apart (socket x y) S
  b : Apart ((socket x y).image g.map) S
  line : ∀ p ∈ A \ socket x y, p.1+p.2≤x+y
  arms : Tracks g x y z

theorem Launch.start (h : Launch A S g x y z k) (u : 3≤k) :
    Reached k g.mirror (!tint g.turn) :=
  ⟨A,h.init,h.pin.recognize h.init u h.size,h.arms.motion h.sym⟩

theorem Launch.grow (h : Launch A S g x y z k) (u : 3≤k) (w : 0<j) :
    Reached (k+8*j) g.mirror (!tint g.turn) := by
  obtain ⟨X,t⟩ := tail_exists w h.arms.start h.arms.range
  have m : BranchCredit ((socket x y).image g.map) (X.image g.map) (tint g.turn) (4*j) := by
    have f := g.chart.branch_map t.cost
    rw [funext g.action,show recolour (!tint g.turn) true=tint g.turn by
      cases tint g.turn <;> rfl] at f
    exact f
  have ca : (X.image g.map).card=35*j := (card_image_of_injective _ g.injective).trans t.size
  have p := h.price
  unfold paired at p
  have l := t.safe h.line
  have r := (strip (g:=g) h.sym l).lift_sdiff (h.arms.clear t)
  have c := p.attach t.cost t.size l
  have y := c.attach m ca r
  have e := (h.pin.far p t.cost h.a l).far c m h.b r
  have a := y.close (by omega) (by rw [(main_result.2.2 _ (by omega)).1];omega)
  rw [show k+4*j+4*j=k+8*j by omega] at a
  exact ⟨_,a,e.recognize a (by omega) h.size,
    h.arms.whole h.sym (card_pos.mpr h.price.flat.non) X⟩

theorem Launch.all (h : Launch A S g x y z k) (u : 3≤k) (j : ℕ) :
    Reached (k+8*j) g.mirror (!tint g.turn) := by
  cases j with
  | zero => exact h.start u
  | succ _ => exact h.grow u (by omega)

end Ternary

end Hex.Honey
