import SeatsReady
import TailsW

/-! The cubic sum is only used to distinguish explicitly listed arms on the same socket. It is never assumed to separate arbitrary shapes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}


def value (p : Pt) := (p.1+43*p.2)^3

def line (x : Panel) := (x.cells.map value).sum

structure Shelf (H : List Pt) (s : Seat) (L : List Panel) : Prop where
  board : DeepBoard H s 4 35 L
  screen : Accepts H s addW L
  positions : (L.map Panel.ix).Nodup
  keys : (L.map line).Nodup

theorem identify {α β : Type} {l : List α} {x y : α} {f : α → β}
    (p : (l.map f).Nodup) (i : x ∈ l) (j : y ∈ l) (e : f x=f y) : x=y := by
  obtain ⟨a,rfl⟩ := List.get_of_mem i
  obtain ⟨b,rfl⟩ := List.get_of_mem j
  have r : a.val=b.val := by
    apply (p.getElem_inj_iff (i:=a.val) (j:=b.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using e
  exact congrArg _ (Fin.ext r : a=b)

variable {H : List Pt} {s t : Seat} {L R' : List Panel} {x y : Panel}

theorem Shelf.number (q : Shelf H s L) (i : x ∈ L) (j : y ∈ L)
    (e : x.cells.toFinset=y.cells.toFinset) : x.ix=y.ix := by
  have r := congrArg (fun U : Finset Pt => ∑ p ∈ U, value p) e
  dsimp only at r
  rw [List.sum_toFinset _ (q.board.basic _ i).2.1,
      List.sum_toFinset _ (q.board.basic _ j).2.1] at r
  exact congrArg Panel.ix (identify q.keys i j r)

theorem Shelf.transfer (q : Shelf H s L) (a : mirrorSide g R' L)
    (i : x ∈ R') (j : y ∈ L) (e : x.cells.toFinset.image g.map=y.cells.toFinset) :
    x.ix=y.ix := by
  obtain ⟨z,k,f,p⟩ := a _ i
  have d := same_iff.mp p
  rw [map_list] at d
  exact f.trans (q.number k j (d.symm.trans e))

end Saddle
end Grow
end Hex.Honey
