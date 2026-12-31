import RouteGrid

/-! Every member of a cross group has its own certificate, even for
unequal part sizes and arbitrary positive excess. -/
namespace Screening.Layers
open Finset Seat
variable {α β γ : Type}

variable {s : ℕ} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

def swapEnds (a : α) (b : β) : α ⊕ β → Grid α β s
  | .inl i => if i = a then R (.inl i) else L (.inl i)
  | .inr j => if j = b then L (.inr j) else R (.inr j)

set_option synthInstance.maxSize 1024

theorem grid_cross (a : α) (b : β) (j : Fin s) :
    Pivotal (grid α β s) (Fintype.card (α ⊕ β)+s) (M (.inr ((a,b),j))) := by
  let U : Finset (Grid α β s) := univ.image (swapEnds a b)
  let V : Finset (Grid α β s) := univ.image fun k : Fin s => M (.inr ((a,b),k))
  have keep (z) : swapEnds a b z ∈ U ∪ V :=
    mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ z)))
  have cover : Blocks (grid α β s) (U ∪ V) := by
    apply grid_cut
    · intro w k
      have m := keep w
      cases w with
      | inl i =>
        by_cases n : i = a
        · exact .inr (.inr (by simpa [swapEnds,n] using m))
        exact .inl (by simpa [swapEnds,n] using m)
      | inr i =>
        by_cases n : i = b
        · exact .inl (by simpa [swapEnds,n] using m)
        exact .inr (.inr (by simpa [swapEnds,n] using m))
    intro i y k
    by_cases u : i = a
    · by_cases v : y = b
      · subst i
        subst y
        exact .inr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨k,mem_univ _,rfl⟩))))
      exact .inr (.inr (by simpa [swapEnds,v] using keep (.inr y)))
    exact .inl (by simpa [swapEnds,u] using keep (.inl i))
  have cu : U.card ≤ Fintype.card (α ⊕ β) := card_image_le.trans card_univ.le
  have cv : V.card ≤ s := card_image_le.trans (by simp)
  have w := card_union_le U V
  have miss (y : Grid α β s) (p : y = L (.inl a) ∨ y = R (.inr b)) : y ∉ U ∪ V := by
    intro m
    rcases mem_union.mp m with u|v
    · obtain ⟨d,_,z⟩ := mem_image.mp u
      subst y
      cases d with
      | inl i => by_cases n : i = a <;> simp [swapEnds,n,L,R] at p
      | inr i => by_cases n : i = b <;> simp [swapEnds,n,L,R] at p
    obtain ⟨d,_,z⟩ := mem_image.mp v
    subst y
    simp [M,L,R] at p
  exact pivotal_of (grid_road (.inr ((a,b),j))) cover (by omega)
    (.inr (miss _ (.inl rfl))) (.inl rfl) (.inr (miss _ (.inr rfl)))

theorem grid_full (s : ℕ) :
    (votes (grid α β s) (Fintype.card (α ⊕ β)+s)).card =
    (s+3)*Fintype.card (α ⊕ β)+s*(Fintype.card α * Fintype.card β) := by
  have all : ∀ e, Pivotal (grid α β s) (Fintype.card (α ⊕ β)+s) e := by
    rintro (i|(⟨i,j⟩|⟨⟨a,b⟩,k⟩)|i)
    · exact (weave_left (g := fun u j => exitAt (s := s) u = j)
        (b := Sum.inl (i,0)) (c := i) enterAt rfl).mono (Nat.le_add_right _ _)
    · exact grid_diag _ _
    · exact grid_cross _ _ _
    exact (weave_right (g := fun u j => exitAt (s := s) u = j)
      (b := Sum.inl (i,0)) (c := i) enterAt rfl).mono (Nat.le_add_right _ _)
  rw [all_vote all]
  simp only [Grid,World3,bundle,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

end Screening.Layers
