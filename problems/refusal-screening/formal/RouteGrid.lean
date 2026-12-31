import RouteWeave

/-! Crossing construction. Parallel diagonal students are distinct
vertices. The same holds for each cross group. -/
namespace Screening.Layers
open Finset Seat
variable {α β γ : Type}

abbrev bundle (α β : Type) (s : ℕ) := ((α ⊕ β) × Fin (s+1)) ⊕ ((α × β) × Fin s)
abbrev Grid (α β : Type) (s : ℕ) := World3 (α ⊕ β) (bundle α β s) (α ⊕ β)
variable {s : ℕ}

def enterAt : bundle α β s → (α ⊕ β)
  | .inl (i,_) => i
  | .inr ((a,_),_) => .inl a

def exitAt : bundle α β s → (α ⊕ β)
  | .inl (i,_) => i
  | .inr ((_,b),_) => .inr b

def grid (α β : Type) (s : ℕ) : Net (Grid α β s) :=
  weave enterAt (fun u j => exitAt u = j)

theorem grid_road (b : bundle α β s) : (grid α β s).route (L (enterAt b)) (M b) (R (exitAt b)) :=
  ⟨b,exitAt b,rfl,rfl,rfl,rfl⟩

theorem grid_cut {T : Finset (Grid α β s)}
    (d : ∀ i (j : Fin (s+1)), L i ∈ T ∨ M (.inl (i,j)) ∈ T ∨ R i ∈ T)
    (c : ∀ a b (j : Fin s),
      L (.inl a) ∈ T ∨ M (.inr ((a,b),j)) ∈ T ∨ R (.inr b) ∈ T) :
    Blocks (grid α β s) T := by
  apply weave_cut
  intro i w eq
  subst w
  rcases i with ⟨i,j⟩|⟨⟨a,b⟩,j⟩
  · exact d i j
  exact c a b j

variable [Fintype α] [Fintype β]

theorem grid_min (s : ℕ) : Minimum (grid α β s) (Fintype.card (α ⊕ β)) :=
  weave_min (v := fun i => Sum.inl (i,0)) (w := id) (fun _ => rfl) (fun _ => rfl)
    Function.injective_id

def standard (i : α ⊕ β) : Grid α β s := match i with
  | .inl a => L (.inl a)
  | .inr b => R (.inr b)

variable [DecidableEq α] [DecidableEq β]

set_option synthInstance.maxSize 1024

theorem grid_diag (i : α ⊕ β) (j : Fin (s+1)) :
    Pivotal (grid α β s) (Fintype.card (α ⊕ β)+s) (M (.inl (i,j))) := by
  let U : Finset (Grid α β s) := (univ.erase i).image standard
  let V : Finset (Grid α β s) := univ.image fun k : Fin (s+1) => M (.inl (i,k))
  have cover : Blocks (grid α β s) (U ∪ V) := by
    apply grid_cut
    · intro w k
      by_cases q : w = i
      · subst w
        exact .inr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨k,mem_univ _,rfl⟩))))
      have m : standard w ∈ U ∪ V :=
        mem_union.mpr (.inl (mem_image.mpr ⟨w,mem_erase.mpr ⟨q,mem_univ _⟩,rfl⟩))
      cases w
      · exact .inl m
      exact .inr (.inr m)
    intro a b k
    by_cases h : Sum.inl a = i
    · have v : Sum.inr b ≠ i := by rw [← h]; simp
      exact .inr (.inr (mem_union.mpr (.inl (mem_image.mpr
        ⟨Sum.inr b,mem_erase.mpr ⟨v,mem_univ _⟩,rfl⟩))))
    exact .inl (mem_union.mpr (.inl (mem_image.mpr
      ⟨Sum.inl a,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩)))
  have cu : U.card ≤ (univ.erase i).card := card_image_le
  have cv : V.card ≤ s+1 := card_image_le.trans (by simp)
  have w := card_erase_add_one (mem_univ i)
  rw [card_univ] at w
  have b := card_union_le U V
  have miss (y : Grid α β s) (p : y = L i ∨ y = R i) : y ∉ U ∪ V := by
    intro m
    rcases mem_union.mp m with u|v
    · obtain ⟨d,md,z⟩ := mem_image.mp u
      have n := (mem_erase.mp md).1
      subst y
      cases d <;> simp [standard,L,R] at p <;> exact n p
    obtain ⟨d,_,z⟩ := mem_image.mp v
    subst y
    simp [M,L,R] at p
  exact pivotal_of (grid_road (.inl (i,j))) cover (by omega)
    (.inr (miss _ (.inl rfl))) (.inl rfl) (.inr (miss _ (.inr rfl)))

end Screening.Layers
