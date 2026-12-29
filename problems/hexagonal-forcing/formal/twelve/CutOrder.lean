import Pendant

/-! Small single-boundary pieces are laminar, and a cut of a prescribed size has a unique support at each covered cell. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}


theorem Pendant.compare (a : Pendant A U p) (b : Pendant A V q) (l : Meets A)
    (i : x ∈ U) (j : x ∈ V) (s : U.card+V.card ≤ A.card) : U ⊆ V ∨ V ⊆ U := by
  by_cases u : p ∈ V
  · by_cases v : q ∈ U
    · have h : A ⊆ U ∪ V := by
        intro y k
        apply l (fun r => r ∈ U ∪ V) _ x (a.sub i) (mem_union_left _ i) y k
        intro y _ z n d m
        rcases mem_union.mp m with o|o
        · by_cases e : z ∈ U
          · exact mem_union_left _ e
          exact mem_union_right _ ((a.boundary y o z n d e).symm ▸ u)
        by_cases e : z ∈ V
        · exact mem_union_right _ e
        exact mem_union_left _ ((b.boundary y o z n d e).symm ▸ v)
      have t := card_union_add_card_inter U V
      have r := card_le_card h
      have g := card_pos.mpr (show (U ∩ V).Nonempty from ⟨x,mem_inter.mpr ⟨i,j⟩⟩)
      omega
    exact .inl (b.enter a.linked a.sub i j v)
  exact .inr (a.enter b.linked b.sub j i u)

theorem Pendant.equal (a : Pendant A U p) (b : Pendant A V q) (l : Meets A)
    (i : x ∈ U) (j : x ∈ V) (s : 2 * U.card ≤ A.card) (f : U.card=V.card) : U=V := by
  rcases a.compare b l i j (by omega) with t|t
  · exact eq_of_subset_of_card_le t f.ge
  exact (eq_of_subset_of_card_le t f.le).symm

theorem Pendant.pin (a : Pendant A U p) (b : Pendant A U q) : p=q := by
  obtain ⟨x,i,_,_,_,d,_⟩ := a.mouth
  exact b.boundary x i p a.outside d.symm a.omitP

noncomputable def stem (H : ℕ → Prop) (A : Finset Pt) : Finset Pt :=
  A.filter (fun x => ¬ ∃ U p, Pendant A U p ∧ H U.card ∧ x ∈ U)

theorem stem_sub (H : ℕ → Prop) (A : Finset Pt) : stem H A ⊆ A :=
  filter_subset _ _

theorem stem_forward (F : Chart c) (i : x ∈ stem H A) : F.f x ∈ stem H (A.image F.f) := by
  obtain ⟨j,t⟩ := mem_filter.mp i
  refine mem_filter.mpr ⟨mem_image_of_mem _ j,?_⟩
  rintro ⟨U,p,g,v,u⟩
  have f := g.map F.inverse
  rw [F.unimage] at f
  apply t
  refine ⟨_,_,f,by rw [card_image_of_injective _ F.inverse.inj];exact v,?_⟩
  simpa only [F.undo] using mem_image_of_mem F.inverse.f u

theorem stem_map (H : ℕ → Prop) (F : Chart c) (A : Finset Pt) :
    stem H (A.image F.f)=(stem H A).image F.f := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ i => stem_forward F i)
  intro x j
  have i := stem_forward F.inverse j
  rw [F.unimage] at i
  exact mem_image.mpr ⟨_,i,F.redo _⟩

end Pendants
end Hex.Honey
