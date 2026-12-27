import ShapeBank
import Mathlib.Data.Fintype.EquivFin

/-! From an indexed family of optima with small congruence classes
to an actual list of pairwise non-congruent representatives. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical

theorem AtLeast.mono {k n m : ℕ} (a : AtLeast k n) (h : m ≤ n) : AtLeast k m := by
  obtain ⟨f,u,g⟩ := a
  refine ⟨fun i => f (Fin.castLE h i),fun _ => u _,?_⟩
  intro i j e
  exact Fin.ext (congrArg (@Fin.val n) (g _ _ e))

theorem half_family {α : Type} {k : ℕ} (S : Finset α) (f : α → Finset Pt)
    (good : ∀ i ∈ S, Optimal (f i) k)
    (pair : ∀ i ∈ S, ∀ j ∈ S, ∀ m ∈ S,
      Congruent (f i) (f j) → Congruent (f i) (f m) → j=i ∨ m=i ∨ j=m) :
    AtLeast k ((S.card+1)/2) := by
  let F := fun i => S.filter fun j => Congruent (f i) (f j)
  let T := S.image F
  have two : ∀ U ∈ T, (U : Finset α).card ≤ 2 := by
    intro U h
    obtain ⟨i,g,rfl⟩ := mem_image.mp h
    by_cases e : ∃ j ∈ F i, j ≠ i
    · obtain ⟨j,b,d⟩ := e
      apply le_trans _ (card_le_two (a:=i) (b:=j))
      apply card_le_card
      intro x hx
      obtain ⟨mj,cj⟩ := mem_filter.mp b
      obtain ⟨mx,cx⟩ := mem_filter.mp hx
      rcases pair i g j mj x mx cj cx with q|rfl|rfl
      · exact (d q).elim
      · simp
      · simp
    have q : F i ⊆ {i} := fun j b => mem_singleton.mpr
      (by_contra fun d => e ⟨j,b,d⟩)
    exact (card_le_card q).trans (by simp)
  have span : S ⊆ T.biUnion id := by
    intro i a
    exact mem_biUnion.mpr ⟨F i,mem_image_of_mem F a,mem_filter.mpr ⟨a,Congruent.refl _⟩⟩
  have big : (S.card+1)/2 ≤ T.card := by
    have v := (card_le_card span).trans (card_biUnion_le.trans (sum_le_sum two))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at v
    omega
  have choose : ∀ U : T, ∃ i ∈ S, F i=U.val := fun U => mem_image.mp U.property
  choose r hr fr using choose
  apply AtLeast.mono (n:=T.card) _ big
  let e := T.equivFin.symm
  refine ⟨fun i => f (r (e i)),fun _ => good _ (hr _),?_⟩
  intro i j a
  apply e.injective
  apply Subtype.ext
  rw [← fr,← fr]
  ext m
  simp only [F,mem_filter]
  exact and_congr_right fun _ => ⟨fun b => a.symm.trans b,fun b => a.trans b⟩

end Hex.Honey.Grow
