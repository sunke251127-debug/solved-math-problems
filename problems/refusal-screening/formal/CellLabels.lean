import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma

/-! Hall labels for the degree criterion in the fixed-end problem.
Use an integer interval in the nonnegative degrees, centered at c
after translating a label p to the diagonal c-p. -/
namespace Screening.Cells
open Finset

variable {ι : Type} {J : Finset ι} {d : ι → ℕ} {c : ℕ}

def Sparse (J : Finset ι) (d : ι → ℕ) (c : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ c → c ≤ b → (J.filter fun x => a ≤ d x ∧ d x ≤ b).card ≤ b+1-a

def Labels (J : Finset ι) (d : ι → ℕ) (c : ℕ) (f : ι → ℕ) : Prop :=
  Set.InjOn f (↑J : Set ι) ∧ ∀ x ∈ J, min c (d x) ≤ f x ∧ f x ≤ max c (d x)

theorem sparse_labels (h : Sparse J d c) :
    ∃ f : ι → ℕ, Labels J d c f := by
  classical
  let L := fun x : ↥J => Icc (min c (d x.val)) (max c (d x.val))
  suffices g : ∀ U : Finset ↥J, U.card ≤ (U.biUnion L).card by
    obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp g
    let F := fun x : ι => if hx : x ∈ J then f ⟨x,hx⟩ else c
    refine ⟨F,?_,?_⟩
    · intro x hx y hy e
      change x ∈ J at hx
      change y ∈ J at hy
      simp only [F,dif_pos hx,dif_pos hy] at e
      exact congrArg Subtype.val (inj e)
    · intro x hx
      simp only [F,dif_pos hx]
      exact mem_Icc.mp (mem ⟨x,hx⟩)
  intro U
  rcases U.eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨x,hx,lo⟩ := exists_min_image U (fun z : ↥J => d z.val) u
  obtain ⟨y,hy,hi⟩ := exists_max_image U (fun z : ↥J => d z.val) u
  let a := min c (d x.val)
  let b := max c (d y.val)
  have sub : U.image Subtype.val ⊆ J.filter (fun i => a ≤ d i ∧ d i ≤ b) := by
    intro i m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨z.property,(min_le_right _ _).trans (lo z hz),
      (hi z hz).trans (le_max_right _ _)⟩
  have cov : Icc a b ⊆ U.biUnion L := by
    intro k mk
    obtain ⟨p,q⟩ := mem_Icc.mp mk
    by_cases v : k ≤ c
    · exact mem_biUnion.mpr ⟨x,hx,mem_Icc.mpr ⟨p,v.trans (le_max_left _ _)⟩⟩
    · exact mem_biUnion.mpr ⟨y,hy,mem_Icc.mpr ⟨(min_le_left _ _).trans (le_of_not_ge v),q⟩⟩
  calc
    U.card = (U.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := card_le_card sub
    _ ≤ b+1-a := h a b (min_le_left _ _) (le_max_left _ _)
    _ = (Icc a b).card := (Nat.card_Icc _ _).symm
    _ ≤ _ := card_le_card cov

end Screening.Cells
