import TreeSplit

/-! Joining trees by one extra link. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {H : Net γ δ} {S : Finset γ} {L : Finset δ} {x : α} {y : γ}

def fused (G : Net α β) (H : Net γ δ) (x : α) (y : γ) :
    Net (α ⊕ γ) (Option (β ⊕ δ)) where
  left
    | none => .inl x
    | some (.inl a) => .inl (G.left a)
    | some (.inr b) => .inr (H.left b)
  right
    | none => .inr y
    | some (.inl a) => .inl (G.right a)
    | some (.inr b) => .inr (H.right b)

noncomputable def jointLinks (E : Finset β) (L : Finset δ) :
    Finset (Option (β ⊕ δ)) := insert none ((mids E L).image some)

@[simp] theorem glue_mem : (none : Option (β ⊕ δ)) ∈ jointLinks E L := by simp [jointLinks]
@[simp] theorem jl {e : β} : some (.inl e) ∈ jointLinks E L ↔ e ∈ E := by simp [jointLinks]
@[simp] theorem jr {e : δ} : some (.inr e) ∈ jointLinks E L ↔ e ∈ L := by simp [jointLinks]

theorem mids_card (A : Finset α) (S : Finset γ) : (mids A S).card=A.card+S.card := by
  have d : Disjoint (A.image (@Sum.inl α γ)) (S.image Sum.inr) := by
    simp [disjoint_left]
  rw [mids,card_union_of_disjoint d,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]

theorem joint_card (a : E.card+1=A.card) (b : L.card+1=S.card) :
    (jointLinks E L).card+1=(mids A S).card := by
  rw [jointLinks,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    mids_card,mids_card]
  omega

theorem fused_good (g : G.Good A E) (h : H.Good S L) (u : x ∈ A) (v : y ∈ S) :
    (G.fused H x y).Good (mids A S) (jointLinks E L) := by
  constructor
  · rintro (_|⟨e|e⟩) m
    · simp [fused,u,v]
    · obtain ⟨a,b,t⟩ := g.sub e (jl.mp m)
      simp [fused,a,b,t]
    obtain ⟨a,b,t⟩ := h.sub e (jr.mp m)
    simp [fused,a,b,t]
  intro P step
  have l := g.conn (fun i => P (.inl i)) (fun e m => step (some (.inl e)) (jl.mpr m))
  have r := h.conn (fun i => P (.inr i)) (fun e m => step (some (.inr e)) (jr.mpr m))
  have q : P (.inl x) ↔ P (.inr y) := step none glue_mem
  have uniform (a) (b : a ∈ mids A S) : P a ↔ P (.inl x) := by
    cases a with
    | inl i => exact ⟨fun z => l i (at_left.mp b) z x u,fun z => l x u z i (at_left.mp b)⟩
    | inr j => exact ⟨fun z => q.mpr (r j (at_right.mp b) z y v),
        fun z => r y v (q.mp z) j (at_right.mp b)⟩
  exact fun i hi z j hj => (uniform j hj).mpr ((uniform i hi).mp z)

theorem fused_subtree {p : α ⊕ γ → Prop}
    (a : G.Subtree A E (fun i => p (.inl i))) (b : H.Subtree S L (fun j => p (.inr j)))
    (u : x ∈ A) (v : y ∈ S)
    (bond : ∀ i ∈ A, p (.inl i) → ∀ j ∈ S, p (.inr j) → p (.inl x) ∧ p (.inr y)) :
    (G.fused H x y).Subtree (mids A S) (jointLinks E L) p := by
  intro Q step
  have l := a (fun i => Q (.inl i)) (fun e m => step (some (.inl e)) (jl.mpr m))
  have r := b (fun i => Q (.inr i)) (fun e m => step (some (.inr e)) (jr.mpr m))
  have cross (i) (hi : i ∈ A) (c : p (.inl i)) (j) (hj : j ∈ S) (d : p (.inr j)) :
      Q (.inl i) ↔ Q (.inr j) := by
    obtain ⟨px,py⟩ := bond i hi c j hj d
    have q : Q (.inl x) ↔ Q (.inr y) := step none glue_mem px py
    exact ⟨fun z => r y v py (q.mp (l i hi c z x u px)) j hj d,
      fun z => l x u px (q.mpr (r j hj d z y v py)) i hi c⟩
  rintro (i|i) hi c z (j|j) hj d
  · exact l i (at_left.mp hi) c z j (at_left.mp hj) d
  · exact (cross i (at_left.mp hi) c j (at_right.mp hj) d).mp z
  · exact (cross j (at_left.mp hj) d i (at_right.mp hi) c).mpr z
  exact r i (at_right.mp hi) c z j (at_right.mp hj) d
end Net
end Hex
