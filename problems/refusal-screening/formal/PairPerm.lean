import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting first sets and marked final points in a random permutation.
No measure theory is used. -/
namespace Screening.Pairs
open Finset Equiv
variable {α : Type} [LinearOrder α] [Fintype α] {A B W : Finset α} {x y : α}

def First (π : Perm α) (A W : Finset α) : Prop :=
  ∀ u ∈ A, ∀ v ∈ W, v ∉ A → π u < π v

def Last (π : Perm α) (A : Finset α) (x : α) : Prop :=
  ∀ u ∈ A, π u ≤ π x

noncomputable def tests (P : Perm α → Prop) : Finset (Perm α) := by
  classical
  exact univ.filter P

@[simp] theorem mem_tests {P : Perm α → Prop} {π : Perm α} :
    π ∈ tests P ↔ P π := by classical simp [tests]

theorem markSum {β : Type} (I : Finset β) (P : β → Perm α → Prop)
    (Q : Perm α → Prop) (h : ∀ π, (∃ i ∈ I, P i π) ↔ Q π)
    (u : ∀ π i, i ∈ I → ∀ j ∈ I, P i π → P j π → i = j) :
    ∑ i ∈ I, (tests (P i)).card = (tests Q).card := by
  classical
  have e : tests Q = I.biUnion (fun i => tests (P i)) := by
    ext π
    simp [← h]
  rw [e, card_biUnion]
  intro i hi j hj ne
  exact disjoint_left.mpr fun π h₁ h₂ => ne (u π i hi j hj
    (mem_tests.mp h₁) (mem_tests.mp h₂))

omit [Fintype α] in
theorem exists_first (π : Perm α) (W : Finset α) (k : ℕ) (le : k ≤ W.card) :
    ∃ A ∈ W.powersetCard k, First π A W := by
  induction k generalizing W with
  | zero => exact ⟨∅, by simp, fun _ h => by simp at h⟩
  | succ k ih =>
    obtain ⟨a,am,ma⟩ := W.exists_min_image π (card_pos.mp (by omega))
    obtain ⟨B,bw,fb⟩ := ih (W.erase a) (by rw [card_erase_of_mem am]; omega)
    obtain ⟨bs,bc⟩ := mem_powersetCard.mp bw
    have na : a ∉ B := fun m => notMem_erase _ _ (bs m)
    refine ⟨insert a B, mem_powersetCard.mpr
      ⟨insert_subset am (bs.trans (erase_subset ..)), by rw [card_insert_of_notMem na, bc]⟩, ?_⟩
    intro x xm y ym ny
    have ne : y ≠ a := fun eq => ny (eq.symm ▸ mem_insert_self _ _)
    rcases mem_insert.mp xm with rfl|h
    · exact lt_of_le_of_ne (ma y ym) (fun eq => ne (π.injective eq.symm))
    · exact fb x h y (mem_erase.mpr ⟨ne,ym⟩) (fun yy => ny (mem_insert_of_mem yy))

omit [Fintype α] in
theorem differ (h : A.card = B.card) (n : A ≠ B) : ∃ x ∈ A, x ∉ B := by
  by_contra! hh
  exact n (eq_of_subset_of_card_le hh h.ge)

omit [Fintype α] in
theorem first_unique (π : Perm α) (a : A ⊆ W) (b : B ⊆ W)
    (c : A.card = B.card) (f : First π A W) (g : First π B W) : A = B := by
  by_contra ne
  obtain ⟨x,xm,xn⟩ := differ c ne
  obtain ⟨y,ym,yn⟩ := differ c.symm (Ne.symm ne)
  exact lt_asymm (f x xm y (b ym) yn) (g y ym x (a xm) xn)

omit [Fintype α] in
theorem swapW (xw : x ∈ W) (yw : y ∈ W) (z : α) :
    swap x y z ∈ W ↔ z ∈ W := by
  by_cases a : z = x
  · subst z; simp [xw,yw]
  by_cases b : z = y
  · subst z; simp [xw,yw]
  rw [swap_apply_of_ne_of_ne a b]

omit [Fintype α] in
theorem move (π : Perm α) (ρ : Perm α)
    (w : ∀ z, ρ z ∈ W ↔ z ∈ W) (a : ∀ z, ρ z ∈ A ↔ z ∈ B) :
    First π A W ↔ First (π * ρ) B W := by
  constructor
  · exact fun f u h v q nv => f (ρ u) ((a u).mpr h) (ρ v) ((w v).mpr q)
      (fun g => nv ((a v).mp g))
  · intro f u h v q nv
    have m := f (ρ.symm u) ((a _).mp (by simpa)) (ρ.symm v)
      ((w _).mp (by simpa)) (fun g => nv (by simpa using (a _).mpr g))
    simpa using m

theorem sameFirst {A B W : Finset α} (a : A ⊆ W) (b : B ⊆ W) (c : A.card = B.card) :
    (tests fun π => First π A W).card = (tests fun π => First π B W).card := by
  by_cases e : A = B
  · rw [e]
  obtain ⟨x,xm,xn⟩ := differ c e
  obtain ⟨y,ym,yn⟩ := differ c.symm (Ne.symm e)
  let J := insert y (A.erase x)
  have jW : J ⊆ W := insert_subset (b ym) ((erase_subset ..).trans a)
  have jC : J.card = B.card := by
    dsimp [J]
    rw [card_insert_of_notMem (by simp [yn]), card_erase_of_mem xm]
    have p := card_pos.mpr ⟨x,xm⟩
    omega
  have swapJ : ∀ z, swap x y z ∈ A ↔ z ∈ J := by
    intro z
    have ne : x ≠ y := by rintro rfl; contradiction
    by_cases zg : z = x
    · subst z; simp [J,ne,yn]
    by_cases zq : z = y
    · subst z; simp [J,xm]
    rw [swap_apply_of_ne_of_ne zg zq]
    simp [J,zg,zq]
  trans (tests fun π => First π J W).card
  · refine card_equiv (Equiv.mulRight (swap x y)) (fun π => ?_)
    rw [mem_tests,mem_tests]
    exact move π (swap x y) (swapW (a xm) (b ym)) swapJ
  · exact sameFirst jW b jC
termination_by (A \ B).card
decreasing_by
  apply card_lt_card
  refine ssubset_iff_of_subset (show J \ B ⊆ A \ B from ?_ ) |>.mpr ?_
  · intro v m
    obtain ⟨vi,vn⟩ := mem_sdiff.mp m
    rcases mem_insert.mp vi with rfl|g
    · contradiction
    · exact mem_sdiff.mpr ⟨(mem_erase.mp g).2,vn⟩
  · exact ⟨x,mem_sdiff.mpr ⟨xm,xn⟩,fun h => by
      rcases mem_insert.mp (mem_sdiff.mp h).1 with rfl|g
      · contradiction
      · exact (mem_erase.mp g).1 rfl⟩

noncomputable def goods (A W : Finset α) : Finset (Perm α) := tests (fun π => First π A W)
noncomputable def flagged (A W : Finset α) (x : α) : Finset (Perm α) :=
  tests (fun π => First π A W ∧ Last π A x)

theorem countFirst (a : A ⊆ W) :
    W.card.choose A.card * (goods A W).card = Fintype.card (Perm α) := by
  classical
  let I := W.powersetCard A.card
  have t := markSum I (fun B π => First π B W) (fun _ => True)
    (fun π => iff_true_intro (exists_first π W A.card (card_le_card a))) (by
      intro π i im j jm fi fj
      obtain ⟨si,ci⟩ := mem_powersetCard.mp im
      obtain ⟨sj,cj⟩ := mem_powersetCard.mp jm
      exact first_unique π si sj (ci.trans cj.symm) fi fj)
  calc
    _ = ∑ _ ∈ I, (goods A W).card := by simp [I]
    _ = _ := by
      have const : ∑ _ ∈ I, (goods A W).card =
          ∑ B ∈ I, (tests fun π => First π B W).card := by
        refine sum_congr rfl fun B m => ?_
        exact sameFirst a (mem_powersetCard.mp m).1 (mem_powersetCard.mp m).2.symm
      rw [const,t]
      simp [tests]

theorem sameLast (a : A ⊆ W) (xm : x ∈ A) (ym : y ∈ A) :
    (flagged A W x).card = (flagged A W y).card := by
  refine card_equiv (Equiv.mulRight (swap x y)) (fun π => ?_)
  simp only [flagged,mem_tests,Equiv.coe_mulRight]
  have e := move π (swap x y) (swapW (a xm) (a ym)) (swapW xm ym)
  rw [e]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h z zm
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_right]
    exact h _ ((swapW xm ym z).mpr zm)
  · intro h z zm
    have hh := h (swap x y z) ((swapW xm ym z).mpr zm)
    simpa using hh

theorem countFlag (a : A ⊆ W) (xm : x ∈ A) :
    W.card.choose A.card * A.card * (flagged A W x).card = Fintype.card (Perm α) := by
  have tot := markSum A (fun y π => First π A W ∧ Last π A y) (fun π => First π A W)
    (by
      intro π
      constructor
      · rintro ⟨_,_,f,_⟩; exact f
      · intro f
        obtain ⟨z,zm,m⟩ := A.exists_max_image π ⟨x,xm⟩
        exact ⟨z,zm,f,m⟩) (by
      rintro π i im j jm ⟨_,u⟩ ⟨_,v⟩
      exact π.injective (le_antisymm (v _ im) (u _ jm)))
  rw [mul_assoc, ← countFirst a]
  congr 1
  calc
    _ = ∑ _ ∈ A, (flagged A W x).card := by simp
    _ = ∑ y ∈ A, (flagged A W y).card := sum_congr rfl fun y hm => sameLast a xm hm
    _ = _ := tot
end Screening.Pairs
