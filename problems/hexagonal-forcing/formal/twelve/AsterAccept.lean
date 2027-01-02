import AsterCover
import AsterSound
import StarCatalogue

/-! A bijective catalogue for the four-wing type from any certified short board. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B : Finset Pt} {D : World} {i j r : D.Area} {t u : D.Gate}
  {s p : Seat} {b : Bool} {F : Chart b} {X Y Z W : List Pt}

variable {d : Desk12} {q : Quad12} {n : ℕ} {keys : List ℤ}

structure Ready (d : Desk12) : Prop where
  ax : ∀ x ∈ d.a, Small x
  by' : ∀ y ∈ d.b, StarPanel postB y
  cz : ∀ z ∈ d.c, StarPanel postC z
  dw : ∀ w ∈ d.d, StarPanel south4 w

theorem Ready.located (h : Ready d) (f : q ∈ d.candidates) : d.Located q := by
  obtain ⟨⟨x,w⟩,p,t⟩ := List.mem_flatMap.mp f
  obtain ⟨⟨y,z⟩,u,rfl⟩ := List.mem_map.mp t
  obtain ⟨v,r⟩ := List.mem_filter.mp u
  obtain ⟨a,d,ad⟩ := mem_sidePairs.mp p
  obtain ⟨b,c,bc⟩ := mem_sidePairs.mp v
  simp only [fourChecks,Bool.and_eq_true] at r
  obtain ⟨⟨⟨ab,ac⟩,bd⟩,cd⟩ := r
  have X := (h.ax _ a).data.1
  have Y := (h.by' _ b).data.1
  have Z := (h.cz _ c).data.1
  have W := (h.dw _ d).data.1
  exact ⟨a,b,c,d,apart_of_clear X Y ab,apart_of_clear X Z ac,
    apart_of_clear X W ad,apart_of_clear Y Z bc,apart_of_clear Y W bd,apart_of_clear Z W cd⟩

theorem Ready.sound (h : Ready d) (z : StarStart) (f : q ∈ d.candidates) :
    Kind q.draw.toFinset ∧ q.draw.Nodup := by
  obtain ⟨a,b,c,d,e⟩ := h.located f
  exact optimal z (h.ax _ a) (h.by' _ b) (h.cz _ c) (h.dw _ d) e

theorem Ready.keeper (u : Ready d) (h : StarStart) :
    ∀ Y ∈ population d, Kind Y.toFinset ∧ Y.Nodup := by
  intro Y m
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp m
  exact u.sound h j

theorem catalogue (h : StarStart) (a : Ready d) (l : Lists d) (p : d.Exhaustive)
    (f : (population d).map shortKey=keys) (z : keys.Nodup) (e : keys.length=n) :
    (population d).length=n ∧ Represents Kind
      (fun i : Fin (population d).length => ((population d).get i).toFinset) := by
  have g := a.keeper h
  have v : Tagged (population d) keys 10 := ⟨fun B m => ⟨(g B m).1.1,(g B m).2⟩,f⟩
  exact v.classified z e (fun _ m => (g _ m).1) move (fun _ => cover p l)

end Aster
end Hex.Honey
