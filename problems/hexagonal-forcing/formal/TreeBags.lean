import RootTree

/-! Tree decompositions. All graphs, host trees and bags are finite.
Connectivity is expressed by propagation of a predicate along edges. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}

def Subtree (T : Net γ δ) (S : Finset γ) (F : Finset δ) (p : γ → Prop) :=
  ∀ Y : γ → Prop, (∀ e ∈ F, p (T.left e) → p (T.right e) → (Y (T.left e) ↔ Y (T.right e))) →
    ∀ x ∈ S, p x → Y x → ∀ y ∈ S, p y → Y y

structure Decomposition (G : Net α β) (A : Finset α) (E : Finset β) where
  Node : Type
  Link : Type
  tree : Net Node Link
  nodes : Finset Node
  links : Finset Link
  good : tree.Good nodes links
  acyclic : links.card+1=nodes.card
  bag : Node → Finset α
  sub : ∀ i ∈ nodes, bag i ⊆ A
  cover : ∀ v ∈ A, ∃ i ∈ nodes, v ∈ bag i
  edges : ∀ e ∈ E, ∃ i ∈ nodes, G.left e ∈ bag i ∧ G.right e ∈ bag i
  running : ∀ v ∈ A, tree.Subtree nodes links (fun x => v ∈ bag x)

def HasWidth (G : Net α β) (A : Finset α) (E : Finset β) (n : ℕ) :=
  ∃ D : Decomposition G A E, ∀ i ∈ D.nodes, (D.bag i).card ≤ n+1

theorem HasWidth.mono {m} (h : G.HasWidth A E n) (l : n ≤ m) : G.HasWidth A E m := by
  obtain ⟨D,w⟩ := h
  exact ⟨D,fun i a => (w i a).trans (Nat.add_le_add_right l 1)⟩

theorem exists_width (h : ∀ e ∈ E, G.left e ∈ A ∧ G.right e ∈ A) :
    ∃ n, G.HasWidth A E n := by
  let T : Net Unit Unit := ⟨id,id⟩
  let D : Decomposition G A E := {
    Node := Unit, Link := Unit, tree := T
    nodes := {()}, links := ∅
    good := ⟨by simp,fun _ _ _ _ g _ _ => g⟩
    acyclic := by simp
    bag := fun _ => A
    sub := fun _ _ => Subset.refl _
    cover := fun _ a => ⟨(),mem_singleton_self _,a⟩
    edges := fun e a => ⟨(),mem_singleton_self _,h e a⟩
    running := fun _ _ _ _ _ _ _ g _ _ _ => g
  }
  exact ⟨A.card,D,fun _ _ => Nat.le_succ _⟩

theorem Decomposition.nonempty (D : Decomposition G A E) : D.nodes.Nonempty :=
  card_pos.mp (by rw [← D.acyclic];omega)

end Net
end Hex
