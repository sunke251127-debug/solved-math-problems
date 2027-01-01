import TreeCore
import Mathlib.Data.Fintype.BigOperators

namespace Screening.TreeTests
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : Test ι} {w : ℕ}

def flexible (D : Test ι) : Finset ι :=
  univ.filter fun i => (i,true) ∈ D.slots ∧ (i,false) ∈ D.slots

def mark (x : ι → Bool) (i : ι) := (i,x i)

omit [Fintype ι] [DecidableEq ι] in
theorem mark_inj (x : ι → Bool) : Function.Injective (mark x) :=
  fun _ _ h => congrArg Prod.fst h

theorem count_slots {x : ι → Bool} (a : ∀ i, (i,x i) ∈ D.slots) :
    Fintype.card ι + (flexible D).card ≤ D.slots.card := by
  let y := fun i => !(x i)
  have d : Disjoint (univ.image (mark x)) ((flexible D).image (mark y)) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,e⟩ := mem_image.mp hq
    have f : j=i := congrArg Prod.fst e
    subst j
    have t : y i=x i := congrArg Prod.snd e
    simp [y] at t
  have h : univ.image (mark x) ∪ (flexible D).image (mark y) ⊆ D.slots := by
    intro p hp
    rcases mem_union.mp hp with u|u
    · obtain ⟨i,_,rfl⟩ := mem_image.mp u
      exact a i
    obtain ⟨i,k,rfl⟩ := mem_image.mp u
    obtain ⟨r,t⟩ := (mem_filter.mp k).2
    unfold mark
    cases y i <;> assumption
  have t := card_le_card h
  rwa [card_union_of_disjoint d,card_image_of_injective _ (mark_inj x),
    card_image_of_injective _ (mark_inj y),card_univ] at t

theorem cap_floor (d : detects D) :
    2 * Fintype.card ι + 2 + (flexible D).card ≤ cost D := by
  obtain ⟨x,a,v,y⟩ := d
  obtain ⟨l,r,u,h,k⟩ := switches v y
  have e : D.anchors=univ := eq_univ_of_forall u
  have j := count_slots k
  simp only [cost,e,h,card_singleton,card_univ,l,r,Bool.false_eq_true,if_false,if_true]
  omega

theorem agree_elsewhere {x y : ι → Bool}
    (a : ∀ i, (i,x i) ∈ D.slots) (b : ∀ i, (i,y i) ∈ D.slots)
    (j : ∀ i ∈ flexible D, x i = y i) : x=y := by
  funext i
  by_contra e
  apply e
  apply j
  have v := a i
  have u := b i
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases p : x i <;> cases q : y i <;> simp_all

theorem sensitive_mass (d : detects D) (b : cost D ≤ 2 * Fintype.card ι + 2 + w)
    (A : Finset (State ι)) (h : ∀ z ∈ A, hit D z) : A.card ≤ 2^w := by
  obtain ⟨a,_,_,_,_,k⟩ := test_shape d
  let f : State ι → (flexible D → Bool) := fun z i => z.1 i.1
  have j : Set.InjOn f ↑A := by
    intro z hz t ht e
    obtain ⟨c,v⟩ := k _ (h z hz)
    obtain ⟨p,u⟩ := k _ (h t ht)
    exact Prod.ext (agree_elsewhere v u fun i hi => congrFun e ⟨i,hi⟩) (c.trans p.symm)
  have l : A.card ≤ (univ : Finset (flexible D → Bool)).card :=
    card_le_card_of_injOn f (fun _ _ => mem_univ _) j
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at l
  exact l.trans (Nat.pow_le_pow_right (by decide) (by have g := cap_floor d; omega))

end Screening.TreeTests
