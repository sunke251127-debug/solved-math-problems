import AreaRead

/-! A strictly intermediate quotient class certifies a cell of the nonterminal part even when all six corner labels coincide. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

variable {f : α → α → Prop} {g : β → β → Prop}

theorem Coding.reorder (C : Coding A α f) (E : Coding A β g)
    (a : u ∈ verts A) (b : v ∈ verts A) (h : f (C.label u) (C.label v)) :
    g (E.label u) (E.label v) := by
  refine state_detect E.law fun t e => ?_
  obtain ⟨s,r,q⟩ := C.decode (E.max_of e)
  rw [← E.truth_send t a,← E.truth_send t b,← q,C.truth_send s a,C.truth_send s b]
  exact r _ _ h

namespace World
variable {D : World} {R : Matrix m}

theorem inner_vertex (C : Coding D.A (Fin m) R.rel) (l : R.legal)
    (a : u ∈ D.U) (i j : Fin m) (h : R.strict i (C.label u)) (w : R.strict (C.label u) j) :
    ¬D.Ends (D.lab u) := by
  obtain ⟨v,b,e,_⟩ := C.both i true
  obtain ⟨t,c,o,_⟩ := C.both j true
  rintro (f|f)
  · have y : D.le (D.lab v) (D.lab u) := C.reorder D.coding b a (by rw [e];exact .inr h)
    have g := D.coding.relabel C b a (f _ y)
    exact R.strict_ne l h (e.symm.trans g)
  have y : D.le (D.lab u) (D.lab t) := C.reorder D.coding a c (by rw [o];exact .inr w)
  have g := D.coding.relabel C c a (f _ y)
  exact R.strict_ne l w (g.symm.trans o)

theorem open_cell (C : Coding D.A (Fin m) R.rel) (l : R.legal)
    (a : p ∈ D.A) (d : I) (i j : Fin m)
    (h : R.strict i (C.label (Honey.corner p d))) (w : R.strict (C.label (Honey.corner p d)) j) :
    p ∈ D.rest := by
  refine mem_sdiff.mpr ⟨a,fun v => ?_⟩
  obtain ⟨t,b⟩ := D.terminals.at_all.mp v
  have u := inner_vertex C l (has_vertex a d) i j h w
  rw [D.room_label (t:=t) b (has_corner p d)] at u
  exact u (D.gate t)

end World

end Hex.Honey
