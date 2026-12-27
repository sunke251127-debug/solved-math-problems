import SpectrumNumber
import Sandwich

/-! The second shape count and its elementary bounds. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
variable {k n : ℕ} {S : Stock}

theorem joint_list (k : ℕ) :
    ∃ n, ∃ f : Fin n → Finset Pt, Represents (fun A => JointOptimal A k) f := by
  obtain ⟨f,h,e⟩ := N_complete k
  let W := {i : Fin (N k) // (maxima (f i)).card=J k}
  let v := (Fintype.equivFin W).symm
  refine ⟨_,fun j => f (v j).val,separated_complete convey_joint
    (fun i => ⟨h _,(v i).property⟩) ?_ ?_⟩
  · intro i j t
    exact v.injective (Subtype.ext (((e _).mp (h _)).unique t (Congruent.refl _)))
  intro A a
  obtain ⟨i,b,_⟩ := (e A).mp a.1
  let w : W := ⟨i,b.max_count.symm.trans a.2⟩
  exact ⟨v.symm w,by rw [v.apply_symm_apply];exact b⟩

noncomputable def jointN (k : ℕ) := (joint_list k).choose

theorem jointN_complete (k : ℕ) :
    ∃ f : Fin (jointN k) → Finset Pt, Represents (fun A => JointOptimal A k) f :=
  (joint_list k).choose_spec

theorem jointN_lower {α : Type} [Fintype α] {f : α → Finset Pt}
    (a : ∀ i, JointOptimal (f i) k) (b : ∀ i j, Congruent (f i) (f j) → i=j) :
    Fintype.card α ≤ jointN k := by
  obtain ⟨g,_,t⟩ := jointN_complete k
  choose v h using fun i => ((t _).mp (a i)).exists
  have inj : Function.Injective v := by
    intro i j e
    have u := h i
    rw [e] at u
    exact b _ _ (u.symm.trans (h j))
  simpa using Fintype.card_le_of_injective v inj

theorem jointN_upper {α : Type} [Fintype α] {f : α → Finset Pt}
    (c : ∀ A, JointOptimal A k → ∃ i, Congruent (f i) A) :
    jointN k ≤ Fintype.card α := by
  obtain ⟨g,a,t⟩ := jointN_complete k
  choose v h using fun i => c _ (a i)
  have inj : Function.Injective v := by
    intro i j e
    have u := h i
    rw [e] at u
    exact ((t _).mp (a j)).unique (u.symm.trans (h j)) (Congruent.refl _)
  simpa using Fintype.card_le_of_injective v inj

theorem JointCatalogue.number (a : JointCatalogue S k n) : jointN k=n := by
  rw [← a.1,← Fintype.card_fin S.length]
  let f (i) := (S.get i).toFinset
  have h (i) := a.2.1 _ (List.get_mem S i)
  exact le_antisymm (jointN_upper (f:=f) (fun A p => ((a.2.2 A).mp p).exists))
    (jointN_lower (f:=f) h (fun _ j t => ((a.2.2 _).mp (h j)).unique t (Congruent.refl _)))

theorem jointN_bounds (k : ℕ) : T k ≤ jointN k ∧ jointN k ≤ N k := by
  obtain ⟨f,_,a⟩ := N_complete k
  refine ⟨?_,(jointN_upper (f:=f) (fun A p => ((a A).mp p.1).exists)).trans (by simp)⟩
  obtain ⟨g,_,t⟩ := jointN_complete k
  let d := univ.image fun i => frequency (g i)
  have m : jointSpectra k ⊆ (d : Set (ℕ → ℕ)) := by
    rintro _ ⟨A,x,rfl⟩
    obtain ⟨i,u,_⟩ := (t A).mp x
    exact mem_image.mpr ⟨i,mem_univ _,funext fun j => (u.frequencies j).symm⟩
  exact (Set.ncard_le_ncard m d.finite_toSet).trans (by
    rw [Set.ncard_coe_finset]
    exact card_image_le.trans (by simp))

theorem SameClass.joint (a : SameClass k n (J k)) : n ≤ jointN k := by
  obtain ⟨f,h,d,_⟩ := a
  simpa using jointN_lower (f:=f) (k:=k) h d

end Hex.Honey.Grow
