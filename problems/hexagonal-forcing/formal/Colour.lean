import Basics

/-!
Two-colouring a tree with prescribed parity differences. The tree is supplied
in rooted form by a parent and a strictly decreasing height. No orientation
of this tree is tied to the order of the matched graph.
-/
namespace Hex
open Finset

structure Rooted (W : Type) where
  parent : W → W
  height : W → ℕ
  descent : ∀ i, parent i ≠ i → height (parent i) < height i

namespace Rooted
variable {W : Type} (T : Rooted W)
noncomputable def colour (d : W → W → Bool) (v : W) : Bool := by
  classical
  exact if hv : T.parent v = v then false
    else xor (colour d (T.parent v)) (d v (T.parent v))
termination_by T.height v
decreasing_by exact T.descent v hv

theorem colour_edge (d : W → W → Bool) (v : W) (hv : T.parent v ≠ v) :
    xor (T.colour d v) (T.colour d (T.parent v)) = d v (T.parent v) := by
  rw [colour, dif_neg hv]
  cases T.colour d (T.parent v) <;> cases d v (T.parent v) <;> rfl
end Rooted

structure Incidence (C V : Type) where
  tree : Rooted (C ⊕ V)
  touch : C → Finset V
  link : ∀ i v, v ∈ touch i →
    tree.parent (.inl i) = .inr v ∨ tree.parent (.inr v) = .inl i

theorem Incidence.parity {C V : Type} (T : Incidence C V) (sign : C → V → Bool) :
    ∃ u : C → Bool, ∃ v : V → Bool, ∀ i x, x ∈ T.touch i → xor (u i) (v x) = sign i x := by
  let d : C ⊕ V → C ⊕ V → Bool := fun a b =>
    match a,b with
    | .inl i, .inr x => sign i x
    | .inr x, .inl i => sign i x
    | _,_ => false
  refine ⟨fun i => T.tree.colour d (.inl i),fun x => T.tree.colour d (.inr x),?_⟩
  intro i x h
  rcases T.link i x h with he|he
  · have hh := T.tree.colour_edge d (.inl i) (by rw [he];simp)
    rw [he] at hh
    exact hh
  · have hh := T.tree.colour_edge d (.inr x) (by rw [he];simp)
    rw [he] at hh
    rw [Bool.xor_comm]
    exact hh

/-- The availability of a different-colour pair is used literally in the
shared sink clause of View.classify. -/
theorem opposed {a b t : Bool} (h : xor a t ≠ xor b t) : a ≠ b := by
  intro he
  exact h (by rw [he])

end Hex
