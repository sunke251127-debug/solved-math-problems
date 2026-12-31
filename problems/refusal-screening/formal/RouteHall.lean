import RoutePack
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-! Direct Hall proof of the packing certificate. A middle vertex
can occupy its own slot. First and last vertices share a pool of
dummy slots. The right vertices use only dummy slots. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

def Floors (D : Net σ) (t : ℕ) := ∀ T, Blocks D T → t ≤ T.card

def Ends (D : Net σ) (C : Finset σ) := ∀ a, a ∈ C ↔ D.col a ≠ middle

def hop (D : Net σ) (a b : σ) :=
  (D.col a = middle ∧ b = a) ∨ (∃ c, D.route a b c) ∨ (∃ x, D.route x a b)

def allow (D : Net σ) (q : ℕ) (a : σ) : σ ⊕ Fin q → Prop
  | .inl b => hop D a b
  | .inr _ => D.col a ≠ middle

variable {C S H : Finset σ} {t q : ℕ}

theorem Ends.cut (h : Ends D C) : Blocks D C := by
  intro a b c m
  exact .inl ((h a).mpr (by simp [(D.valid m).1]))

theorem Ends.deficit [DecidableEq σ] (h : Ends D C) (min : Floors D t)
    (adj : ∀ x ∈ S, ∀ y, hop D x y → y ∈ H) : t+S.card ≤ C.card+H.card := by
  have mid : S \ C ⊆ H := by
    intro x mx
    obtain ⟨u,v⟩ := mem_sdiff.mp mx
    have p : D.col x = middle := Classical.byContradiction fun e => v ((h x).mpr e)
    exact adj x u x (.inl ⟨p,rfl⟩)
  have cut : Blocks D ((C \ S) ∪ (H \ (S \ C))) := by
    intro a b c m
    by_cases i : a ∈ S
    · by_cases j : b ∈ S
      · have mc : c ∈ C := (h c).mpr (by simp [(D.valid m).2.2])
        exact .inr (.inr (mem_union.mpr (.inr (mem_sdiff.mpr
          ⟨adj b j c (.inr (.inr ⟨a,m⟩)),fun w => (mem_sdiff.mp w).2 mc⟩))))
      exact .inr (.inl (mem_union.mpr (.inr (mem_sdiff.mpr
        ⟨adj a i b (.inr (.inl ⟨c,m⟩)),fun w => j (mem_sdiff.mp w).1⟩))))
    exact .inl (mem_union.mpr (.inl (mem_sdiff.mpr
      ⟨(h a).mpr (by simp [(D.valid m).1]),i⟩)))
  have b := (min _ cut).trans (card_union_le _ _)
  have v := card_sdiff_add_card_eq_card mid
  have w := card_sdiff_add_card_inter C S
  have z := card_sdiff_add_card_inter S C
  rw [inter_comm S C] at z
  omega

theorem Ends.assign [Fintype σ] (h : Ends D C) (min : Floors D t)
    (eq : C.card = t+q) :
    ∃ f : σ → σ ⊕ Fin q, Function.Injective f ∧ ∀ x, allow D q x (f x) := by
  classical
  let L := fun x => univ.filter (allow D q x)
  suffices g : ∀ S : Finset σ, S.card ≤ (S.biUnion L).card by
    obtain ⟨f,u,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp g
    exact ⟨f,u,fun x => (mem_filter.mp (v x)).2⟩
  intro S
  let M : Finset (σ ⊕ Fin q) := univ.filter (fun y => ∃ x ∈ S, allow D q x y)
  have eqM : S.biUnion L = M := by
    ext x
    simp [L,M]
  rw [eqM]
  by_cases v : ∃ x ∈ S, x ∈ C
  · obtain ⟨x,mx,xc⟩ := v
    let H := univ.filter fun y : σ => Sum.inl y ∈ M
    have ain : ∀ a ∈ S, ∀ b, hop D a b → b ∈ H := by
      intro a ma b p
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,a,ma,p⟩⟩
    have b := h.deficit min ain
    let L : Finset (σ ⊕ Fin q) := H.image Sum.inl
    let R : Finset (σ ⊕ Fin q) := (univ : Finset (Fin q)).image Sum.inr
    have l : L.card = H.card := card_image_of_injective _ Sum.inl_injective
    have r : R.card = q := by
      unfold R
      rw [card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
    have dis : Disjoint L R := by
      apply disjoint_left.mpr
      intro y my ny
      obtain ⟨u,_,rfl⟩ := mem_image.mp my
      obtain ⟨w,_,t⟩ := mem_image.mp ny
      cases t
    have sub : L ∪ R ⊆ M := by
      intro y my
      rcases mem_union.mp my with l'|r'
      · obtain ⟨a,ma,rfl⟩ := mem_image.mp l'
        exact (mem_filter.mp ma).2
      obtain ⟨d,_,rfl⟩ := mem_image.mp r'
      exact mem_filter.mpr ⟨mem_univ _,x,mx,(h _).mp xc⟩
    have z := card_le_card sub
    rw [card_union_of_disjoint dis,l,r] at z
    omega
  refine card_le_card_of_injOn Sum.inl ?_ (Sum.inl_injective.injOn)
  intro x m
  have col : D.col x = middle := Classical.byContradiction fun e => v ⟨x,m,(h _).mpr e⟩
  exact mem_filter.mpr ⟨mem_univ _,x,m,Or.inl ⟨col,rfl⟩⟩

end Screening.Layers
