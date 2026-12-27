import TreeBags

/-! Insert a node at the midpoint of every tree edge. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

def splitTree (G : Net α β) : Net (α ⊕ β) (β × Bool) where
  left := fun z => Sum.inl (if z.2 then G.left z.1 else G.right z.1)
  right := fun z => Sum.inr z.1

noncomputable def mids (A : Finset α) (T : Finset β) : Finset (α ⊕ β) :=
  A.image Sum.inl ∪ T.image Sum.inr
def arcs (T : Finset β) := T ×ˢ (univ : Finset Bool)

theorem mid_iff {u : α ⊕ β} : u ∈ mids A T ↔
    (∃ v ∈ A, u=Sum.inl v) ∨ (∃ e ∈ T, u=Sum.inr e) := by
  simp only [mids,mem_union,mem_image]
  grind

@[simp] theorem at_left : Sum.inl v ∈ mids A T ↔ v ∈ A := by simp [mids]
@[simp] theorem at_right : Sum.inr e ∈ mids A T ↔ e ∈ T := by simp [mids]
@[simp] theorem arc_iff {b : Bool} : (e,b) ∈ arcs T ↔ e ∈ T := by simp [arcs]

theorem split_good (h : G.Good A T) : G.splitTree.Good (mids A T) (arcs T) := by
  constructor
  · rintro ⟨e,b⟩ m
    obtain ⟨l,r,_⟩ := h.sub e (arc_iff.mp m)
    cases b <;> simp [splitTree,l,r,arc_iff.mp m]
  intro P go
  have la (e) (m : e ∈ T) : P (.inl (G.left e)) ↔ P (.inr e) := go (e,true) (arc_iff.mpr m)
  have ra (e) (m : e ∈ T) : P (.inl (G.right e)) ↔ P (.inr e) := go (e,false) (arc_iff.mpr m)
  have travel := h.conn (fun v => P (.inl v)) fun e m => (la e m).trans (ra e m).symm
  have lift {u} (hu : u ∈ mids A T) : ∃ v ∈ A, P u ↔ P (.inl v) := by
    rcases mid_iff.mp hu with ⟨v,a,rfl⟩|⟨e,b,rfl⟩
    · exact ⟨v,a,Iff.rfl⟩
    exact ⟨_,(h.sub e b).1,(la e b).symm⟩
  intro x hx m y hy
  obtain ⟨u,a,q⟩ := lift hx
  obtain ⟨v,b,r⟩ := lift hy
  exact r.mpr (travel _ a (q.mp m) _ b)

theorem split_card (s : T.card+1=A.card) : (arcs T).card+1=(mids A T).card := by
  have d : Disjoint (A.image (@Sum.inl α β)) (T.image Sum.inr) := by
    simp [disjoint_left]
  rw [mids,card_union_of_disjoint d,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,arcs,card_product,card_univ,Fintype.card_bool]
  omega

def uses (G : Net α β) (B : Finset β) (x : α ⊕ β) : Prop :=
  match x with
  | Sum.inl v => ∃ t ∈ B, G.hit v t
  | Sum.inr t => t ∈ B

noncomputable def verticesOf (G : Net α β) (E : Finset β) :=
  E.biUnion fun e => {G.left e,G.right e}

theorem uses_vertex : v ∈ G.verticesOf E ↔ ∃ t ∈ E, G.hit v t := by
  simp only [verticesOf,mem_biUnion,mem_insert,mem_singleton,hit]
  grind

/-- Each omitted edge has a connected support in the spanning tree
containing both its endpoints. The support may have extra branches. -/
def Routes [DecidableEq β] (G : Net α β) (E T : Finset β) (via : β → Finset β) :=
  ∀ e ∈ E \ T, e ∈ via e ∧
    ∀ P : α → Prop, (∀ t ∈ T, t ∈ via e → (P (G.left t) ↔ P (G.right t))) →
      P (G.left e) → ∀ v ∈ G.verticesOf (via e), P v

end Net
end Hex
