import TreeHighest

/-! Lower bounds from branch sets, without assuming a separate
minor-monotonicity theorem. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {C K : Finset α}

structure Branch (G : Net α β) (A : Finset α) (E : Finset β) (C : Finset α) : Prop where
  non : C.Nonempty
  sub : C ⊆ A
  linked : G.Subtree A E (fun v => v ∈ C)

def Cross (G : Net α β) (E : Finset β) (C K : Finset α) : Prop :=
  ∃ e ∈ E, (G.left e ∈ C ∧ G.right e ∈ K) ∨ (G.left e ∈ K ∧ G.right e ∈ C)

instance [DecidableEq α] (G : Net α β) (E : Finset β) (C K : Finset α) :
    Decidable (G.Cross E C K) := by unfold Cross; infer_instance

namespace Decomposition
variable (D : G.Decomposition A E)

def touches (C : Finset α) (x : D.Node) := ∃ v ∈ C, v ∈ D.bag x

theorem meets (c : G.Branch A E C) : ∃ x ∈ D.nodes, D.touches C x := by
  obtain ⟨v,m⟩ := c.non
  obtain ⟨x,b,w⟩ := D.cover v (c.sub m)
  exact ⟨_,b,_,m,w⟩

theorem joint (c : G.Cross E C K) : ∃ x ∈ D.nodes, D.touches C x ∧ D.touches K x := by
  obtain ⟨e,b,q⟩ := c
  obtain ⟨x,m,l,r⟩ := D.edges e b
  rcases q with ⟨j,k⟩|⟨j,k⟩
  · exact ⟨x,m,⟨_,j,l⟩,_,k,r⟩
  exact ⟨x,m,⟨_,k,r⟩,_,j,l⟩

theorem continuous (c : G.Branch A E C) :
    D.tree.Subtree D.nodes D.links (D.touches C) := by
  intro Y go
  let Z (v) := ∃ i ∈ D.nodes, v ∈ D.bag i ∧ Y i
  have spread (v) (b : v ∈ C) (i) (h : i ∈ D.nodes) (m : v ∈ D.bag i) : Z v ↔ Y i := by
    refine ⟨?_,fun y => ⟨i,h,m,y⟩⟩
    rintro ⟨j,d,t,q⟩
    exact D.running v (c.sub b) Y
      (fun e u l r => go _ u ⟨v,b,l⟩ ⟨v,b,r⟩) j d t q i h m
  have along (e) (m : e ∈ E) (l : G.left e ∈ C) (r : G.right e ∈ C) :
      Z (G.left e) ↔ Z (G.right e) := by
    obtain ⟨x,b,s,t⟩ := D.edges _ m
    exact (spread _ l x b s).trans (spread _ r x b t).symm
  rintro x a ⟨v,b,l⟩ q y d ⟨w,g,r⟩
  exact (spread _ g y d r).mp (c.linked Z along v (c.sub b) b
    ⟨x,a,l,q⟩ w (c.sub g) g)
end Decomposition

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem minor_bound {w : ℕ} (h : G.HasWidth A E w) (f : ι → Finset α)
    (c : ∀ i, G.Branch A E (f i)) (d : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (deg : ∀ i, ∃ L : Finset ι, n < L.card ∧ ∀ j ∈ L, i=j ∨ G.Cross E (f i) (f j)) :
    n ≤ w := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨i,x,m,b,near⟩ := deepest D.good D.acyclic (fun i => D.touches (f i))
    (fun i => D.continuous (c i)) (fun i => D.meets (c i))
  obtain ⟨L,l,s⟩ := deg i
  have hits (j : ↥L) : ∃ v : ↥(D.bag x), v.val ∈ f j.val := by
    have t : D.touches (f j.val) x := by
      rcases s _ j.property with rfl|z
      · exact b
      exact near _ (D.joint z)
    obtain ⟨v,u,p⟩ := t
    exact ⟨⟨v,p⟩,u⟩
  choose q hq using hits
  have inj : Function.Injective q := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (d _ _ ne) (hq i) (by rw [eq]; exact hq j)
  have a : L.card ≤ (D.bag x).card := by simpa using Fintype.card_le_of_injective q inj
  exact Nat.le_of_lt_succ (l.trans_le (a.trans (hD _ m)))

end Net
end Hex
