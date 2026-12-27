import TreeSplit

/-! Picking a shortest-path spanning tree and ruling out nonempty
even subgraphs of a tree. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}


theorem Good.spanning (g : G.Good A E) (a : A.Nonempty) :
    ∃ T ⊆ E, G.Good A T ∧ T.card+1=A.card := by
  obtain ⟨x,m⟩ := a
  have z (v) (hv : v ∈ A.erase x) :=
    predecessor g.conn m (mem_erase.mp hv).2 (mem_erase.mp hv).1
  choose f hf p hp using z
  let T := (A.erase x).attach.image (fun v => f v.val v.property)
  have sub : T ⊆ E := by
    intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact hf _ _
  have small : T.card ≤ A.card-1 := by
    unfold T
    exact card_image_le.trans (by rw [card_attach,card_erase_of_mem m])
  have gt : G.Good A T := by
    refine ⟨fun e b => g.sub _ (sub b),?_⟩
    intro P go
    have back (v) (b : v ∈ A) : P v ↔ P x := by
      induction v using WellFounded.induction (measure (G.level E x)).wf with
      | h v ih =>
        by_cases t : v=x
        · rw [t]
        have w := mem_erase.mpr ⟨t,b⟩
        obtain ⟨step,short⟩ := hp _ w
        have y : f v w ∈ T := mem_image.mpr ⟨⟨v,w⟩,mem_attach ..,rfl⟩
        have h := go _ y
        obtain ⟨l,r,_⟩ := g.sub _ (hf _ w)
        apply Iff.trans _ (ih (p v w) short (by unfold Travels at step; grind))
        unfold Travels at step
        grind
    exact fun u hu yes v hv => (back _ hv).mpr ((back _ hu).mp yes)
  have c := gt.min_edges m
  have := card_pos.mpr (show A.Nonempty from ⟨x,m⟩)
  exact ⟨T,sub,gt,by omega⟩

theorem Good.tree_trivial [DecidableEq α] (t : G.Good A T) (z : T.card+1=A.card) (a : v ∈ A)
    {F} (h : F ∈ G.cycles A T v) : F=∅ := by
  have q := t.cycle_size a
  rw [z,Nat.sub_self,pow_zero,card_eq_one] at q
  obtain ⟨X,hX⟩ := q
  have empty : ∅ ∈ G.cycles A T v := mem_cycles.mpr ⟨empty_subset _,by simp [degree]⟩
  rw [hX,mem_singleton] at h empty
  exact h.trans empty.symm

theorem Good.chord [DecidableEq α] [DecidableEq β] (g : G.Good A E) (t : G.Good A T) (a : v ∈ A) (s : T ⊆ E)
    (h : e ∈ E \ T) :
    ∃ F ∈ G.cycles A E v, e ∈ F ∧ F ⊆ insert e T := by
  obtain ⟨m,ne⟩ := mem_sdiff.mp h
  have sub := insert_subset m s
  have big : G.Good A (insert e T) :=
    ⟨fun b u => g.sub _ (sub u), fun P i => t.conn P (fun f k => i f (mem_insert_of_mem k))⟩
  obtain ⟨F,c,u⟩ := big.on_cycle a (mem_insert_self e T) (by rw [erase_insert ne]; exact t.conn)
  exact ⟨_,lift_cycle big sub c,u,(mem_cycles.mp c).1⟩
end Net
end Hex
