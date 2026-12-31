import RouteWeave

/-! A forest with t components, x branches per component and
y leaves per branch. Its entire population is pivotal at excess x+y-2. -/
namespace Screening.Layers
open Finset Seat
variable {α β γ : Type}

abbrev Tree3 (α β γ : Type) := World3 α (α × β) ((α × β) × γ)

def tree (α β γ : Type) : Net (Tree3 α β γ) :=
  weave Prod.fst fun u w => w.1 = u

variable [Fintype α] [Fintype β] [Fintype γ]
  {s : ℕ}

omit [Fintype β] [Fintype γ] in
theorem tree_min (x : β) (y : γ) : Minimum (tree α β γ) (Fintype.card α) :=
  weave_min (v := fun i => (i,x)) (w := fun i => ((i,x),y)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ q => congrArg (fun a => a.1.1) q)

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [Fintype γ] in
theorem tree_middle (i : α) (x : β) (y : γ) (k : Fintype.card β ≤ s+1) :
    Pivotal (tree α β γ) (Fintype.card α+s) (M (i,x)) := by
  let U : Finset (Tree3 α β γ) := (univ.erase i).image L
  let V : Finset (Tree3 α β γ) := univ.image (fun j => M (i,j))
  have cut : Blocks (tree α β γ) (U ∪ V) := by
    apply weave_cut
    rintro ⟨a,b⟩ w _
    by_cases p : a = i
    · subst a
      exact .inr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨b,mem_univ _,rfl⟩))))
    exact .inl (mem_union.mpr (.inl (mem_image.mpr
      ⟨a,mem_erase.mpr ⟨p,mem_univ _⟩,rfl⟩)))
  have cu : U.card ≤ (univ.erase i).card := card_image_le
  have cv : V.card ≤ Fintype.card β := card_image_le.trans card_univ.le
  have w := card_erase_add_one (mem_univ i)
  rw [card_univ] at w
  have b := card_union_le U V
  have p : (tree α β γ).route (L i) (M (i,x)) (R ((i,x),y)) :=
    ⟨(i,x),((i,x),y),rfl,rfl,rfl,rfl⟩
  exact pivotal_of p cut (by omega) (.inr (by simp [U,V,L,M])) (.inl rfl)
    (.inr (by simp [U,V,L,M,R]))

theorem tree_last (i : α) (x : β) (y : γ)
    (k : Fintype.card β + Fintype.card γ = s+2) :
    Pivotal (tree α β γ) (Fintype.card α+s) (R ((i,x),y)) := by
  let U : Finset (Tree3 α β γ) := (univ.erase i).image L
  let V : Finset (Tree3 α β γ) := (univ.erase x).image (fun j => M (i,j))
  let W : Finset (Tree3 α β γ) := univ.image (fun z => R ((i,x),z))
  have cut : Blocks (tree α β γ) (U ∪ V ∪ W) := by
    apply weave_cut
    rintro ⟨a,b⟩ ⟨j,z⟩ q
    change j = (a,b) at q
    subst j
    by_cases p : a = i
    · subst a
      by_cases v : b = x
      · subst b
        exact .inr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨z,mem_univ _,rfl⟩))))
      exact .inr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
        ⟨b,mem_erase.mpr ⟨v,mem_univ _⟩,rfl⟩))))))
    exact .inl (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr
      ⟨a,mem_erase.mpr ⟨p,mem_univ _⟩,rfl⟩)))))
  have cu : U.card ≤ (univ.erase i).card := card_image_le
  have cv : V.card ≤ (univ.erase x).card := card_image_le
  have cw : W.card ≤ Fintype.card γ := card_image_le.trans card_univ.le
  have u := card_erase_add_one (mem_univ i)
  have v := card_erase_add_one (mem_univ x)
  rw [card_univ] at u v
  have b := card_union_le U V
  have c := card_union_le (U ∪ V) W
  have p : (tree α β γ).route (L i) (M (i,x)) (R ((i,x),y)) :=
    ⟨(i,x),((i,x),y),rfl,rfl,rfl,rfl⟩
  exact pivotal_of p cut (by omega) (.inr (by simp [U,V,W,L,M,R]))
    (.inr (by simp [U,V,W,L,M,R])) (.inl rfl)

theorem tree_full (x : β) (y : γ) (k : Fintype.card β + Fintype.card γ = s+2) :
    (votes (tree α β γ) (Fintype.card α+s)).card =
    Fintype.card α * (1+Fintype.card β*(Fintype.card γ+1)) := by
  have n : 0 < Fintype.card γ := Fintype.card_pos_iff.mpr ⟨y⟩
  have all : ∀ e, Pivotal (tree α β γ) (Fintype.card α+s) e := by
    rintro (i|⟨i,j⟩|⟨⟨i,j⟩,l⟩)
    · exact (weave_left (g := fun u (w : (α × β) × γ) => w.1 = u)
        (b := (i,x)) (c := ((i,x),y)) Prod.fst rfl).mono (Nat.le_add_right _ _)
    · exact tree_middle _ _ y (by omega)
    exact tree_last _ _ _ k
  rw [all_vote all]
  simp only [Tree3,World3,Fintype.card_sum,Fintype.card_prod]
  ring

end Screening.Layers
