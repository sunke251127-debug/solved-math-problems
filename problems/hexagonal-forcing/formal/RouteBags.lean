import TreeSplit

/-! The endpoint-bag construction of Bodlaender, Theorem 71,
with the paths replaced by connected supports. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}


noncomputable def basic (G : Net α β) (u : α ⊕ β) : Finset α :=
  match u with
  | .inl a => {a}
  | .inr t => {G.left t,G.right t}

variable [DecidableEq β]

noncomputable def loadAt (G : Net α β) (E T : Finset β) (via : β → Finset β) (u : α ⊕ β) :=
  (E \ T).filter fun e => G.uses (via e) u

noncomputable def bagAt (G : Net α β) (E T : Finset β) (via : β → Finset β) (u : α ⊕ β) :=
  G.basic u ∪ (G.loadAt E T via u).image G.left

theorem carry_iff {u : α ⊕ β} : v ∈ G.bagAt E T via u ↔
    v ∈ G.basic u ∨ ∃ e ∈ E \ T, G.uses (via e) u ∧ G.left e=v := by
  simp only [bagAt,loadAt,mem_union,mem_image,mem_filter,and_assoc]

theorem carry_left (v : α) : v ∈ G.bagAt E T via (.inl v) :=
  carry_iff.mpr (.inl (mem_singleton_self _))

theorem carry_step {u : α ⊕ β} (he : e ∈ E \ T) (hu : G.uses (via e) u) :
    G.left e ∈ G.bagAt E T via u :=
  carry_iff.mpr (.inr ⟨e,he,hu,rfl⟩)

theorem carry_running (r : G.Routes E T via) (v : α) :
    G.splitTree.Subtree (mids A T) (arcs T) (fun u => v ∈ G.bagAt E T via u) := by
  intro Y step
  have adj (t) (ht : t ∈ T) (z) (hz : G.hit z t)
      (l : v ∈ G.bagAt E T via (.inl z)) (m : v ∈ G.bagAt E T via (.inr t)) :
      Y (.inl z) ↔ Y (.inr t) := by
    rcases hz with rfl|rfl
    · exact step (t,true) (arc_iff.mpr ht) l m
    · exact step (t,false) (arc_iff.mpr ht) l m
  have uniform (u) (mu : u ∈ mids A T) (hu : v ∈ G.bagAt E T via u) :
      Y u ↔ Y (.inl v) := by
    rcases carry_iff.mp hu with base|⟨e,he,use,rfl⟩
    · cases u with
      | inl z => have h : v=z := mem_singleton.mp base
                 rw [h]
      | inr t =>
        have h : G.hit v t := by simp only [basic,mem_insert,mem_singleton] at base; unfold hit; grind
        exact (adj _ (at_right.mp mu) _ h (carry_left v) hu).symm
    have turn (t) (ht : t ∈ T) (b : t ∈ via e) (z) (hz : G.hit z t) :
        Y (.inl z) ↔ Y (.inr t) :=
      adj _ ht _ hz (carry_step he ⟨t,b,hz⟩) (carry_step he b)
    have path : ∀ z ∈ G.verticesOf (via e), Y (.inl z) ↔ Y (.inl (G.left e)) := by
      apply (r e he).2 (fun z => Y (.inl z) ↔ Y (.inl (G.left e))) _ Iff.rfl
      intro t ht b
      exact iff_congr ((turn _ ht b _ (.inl rfl)).trans (turn _ ht b _ (.inr rfl)).symm) Iff.rfl
    cases u with
    | inl z => exact path z (uses_vertex.mpr use)
    | inr t => exact (turn _ (at_right.mp mu) use _ (.inl rfl)).symm.trans (path _ (uses_vertex.mpr ⟨t,use,.inl rfl⟩))
  intro x mx hx a y my hy
  exact (uniform _ my hy).mpr ((uniform _ mx hx).mp a)

theorem route_width (g : G.Good A E) (t : G.Good A T) (z : T.card+1=A.card)
    (r : G.Routes E T via) (vert : ∀ v ∈ A, (G.loadAt E T via (.inl v)).card ≤ n)
    (edge : ∀ e ∈ T, (G.loadAt E T via (.inr e)).card+1 ≤ n) :
    G.HasWidth A E n := by
  have sub (u) (hu : u ∈ mids A T) : G.bagAt E T via u ⊆ A := by
    intro v hv
    rcases carry_iff.mp hv with b|⟨e,m,_,rfl⟩
    · cases u with
      | inl a => exact mem_singleton.mp b ▸ at_left.mp hu
      | inr e =>
        obtain ⟨l,p,_⟩ := t.sub _ (at_right.mp hu)
        simp only [basic,mem_insert,mem_singleton] at b
        grind
    exact (g.sub _ (mem_sdiff.mp m).1).1
  have covered (e) (m : e ∈ E) : ∃ u ∈ mids A T,
      G.left e ∈ G.bagAt E T via u ∧ G.right e ∈ G.bagAt E T via u := by
    by_cases h : e ∈ T
    · exact ⟨.inr e,at_right.mpr h,carry_iff.mpr (.inl (by simp [basic])),
        carry_iff.mpr (.inl (by simp [basic]))⟩
    have b := mem_sdiff.mpr ⟨m,h⟩
    exact ⟨.inl (G.right e),at_left.mpr (g.sub _ m).2.1,carry_step b ⟨e,(r _ b).1,.inr rfl⟩,
      carry_left _⟩
  let D : G.Decomposition A E := {
    Node := α ⊕ β, Link := β × Bool
    tree := G.splitTree, nodes := mids A T, links := arcs T
    good := split_good t, acyclic := split_card z
    bag := G.bagAt E T via, sub := sub
    cover := fun v m => ⟨.inl v,at_left.mpr m,carry_left _⟩
    edges := covered, running := fun v _ => carry_running r v
  }
  refine ⟨D,?_⟩
  intro u m
  change (G.bagAt E T via u).card ≤ _
  change u ∈ mids A T at m
  unfold bagAt
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  cases u with
  | inl v => have a := vert _ (at_left.mp m)
             simp only [basic,card_singleton]; omega
  | inr e =>
    have b : (G.basic (.inr e)).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by rw [card_singleton])
    have a := edge _ (at_right.mp m)
    omega

end Net
end Hex
