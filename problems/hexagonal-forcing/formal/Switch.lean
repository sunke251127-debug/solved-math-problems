import Basics

/-! The simultaneous switch on one side of the incidence tree.
Use the same theorem with the opposite order for the second side. -/
namespace Hex

open Finset
variable {V C : Type} [DecidableEq V]
variable {r : V → V → Prop}

/-- A light hub has two dedicated ports. A heavy hub is any F region
not currently proposed. A shared sink with only proposed neighbours
is covered by two hubs of different colours. A private vertex below a
proposed stopping point may be forced in the reverse direction. -/
structure View (C V : Type) [DecidableEq V] (r : V → V → Prop) where
  refl : ∀ v, r v v
  trans : ∀ x y z, r x y → r y z → r x z
  S : Finset V
  hubs : Finset C
  propose : Finset C
  sub : propose ⊆ hubs
  ports : C → Finset V
  stop : C → V
  ccol : C → Bool
  scol : V → Bool
  inside : ∀ i ∈ hubs, ports i ⊆ S
  size : ∀ i ∈ propose, (ports i).card = 2
  privatePorts : ∀ i ∈ propose, ∀ j ∈ propose, ∀ v ∈ ports i, v ∈ ports j → i=j
  eqcol : ∀ i ∈ propose, ∀ v ∈ ports i, scol v = ccol i
  split : ∀ i ∈ hubs, i ∉ propose → ∀ b : Bool, ∃ v ∈ ports i, scol v ≠ b
  ancestors : ∀ i ∈ propose, ∀ x ∈ S, r x (stop i) ↔ x ∈ ports i
  classify : ∀ v, v ∈ S ∨
    (∃ s ∈ S, r s v ∧ ∀ i ∈ propose, s ∉ ports i) ∨
    (∃ i ∈ hubs, (∀ p ∈ ports i, r p v) ∧ (i ∈ propose → r v (stop i))) ∨
    (∃ i ∈ propose, ∃ j ∈ propose, ccol i ≠ ccol j ∧
      (∀ p ∈ ports i, r p v) ∧ ∀ p ∈ ports j, r p v)

namespace View
variable (D : View C V r)
def chosen (b : Bool) := D.propose.filter fun i => D.ccol i = b
def lost (b : Bool) := (D.chosen b).biUnion D.ports

theorem memLost {b : Bool} {v : V} :
    v ∈ D.lost b ↔ ∃ i ∈ D.chosen b, v ∈ D.ports i := mem_biUnion

theorem lost_sub (b : Bool) : D.lost b ⊆ D.S := by
  intro v h
  obtain ⟨i,hi,hv⟩ := D.memLost.mp h
  exact D.inside i (D.sub (mem_filter.mp hi).1) hv

theorem lost_colour {b : Bool} {v : V} (h : v ∈ D.lost b) : D.scol v = b := by
  obtain ⟨i,hi,hv⟩ := D.memLost.mp h
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  exact (D.eqcol i hi _ hv).trans hb

theorem cost (b : Bool) : (D.lost b).card = (D.chosen b).card * 2 := by
  unfold lost
  have dis : Set.PairwiseDisjoint (↑(D.chosen b)) D.ports := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (D.privatePorts _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 x hx hy)
  rw [card_biUnion dis]
  calc
    _ = ∑ _i ∈ D.chosen b, 2 := by
      apply sum_congr rfl
      intro i hi
      exact D.size i (mem_filter.mp hi).1
    _ = _ := by simp

theorem has_remaining (b : Bool) (i : C) (hi : i ∈ D.hubs) (hno : i ∉ D.chosen b) :
    ∃ x ∈ D.S \ D.lost b, x ∈ D.ports i := by
  by_cases pr : i ∈ D.propose
  · have hne : D.ccol i ≠ b := fun h => hno (mem_filter.mpr ⟨pr,h⟩)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.ports i).card by rw [D.size _ pr];decide)
    exact ⟨x,mem_sdiff.mpr ⟨D.inside i hi hx,fun he =>
      hne ((D.eqcol i pr x hx).symm.trans (D.lost_colour he))⟩,hx⟩
  · obtain ⟨x,hx,hnb⟩ := D.split i hi pr b
    exact ⟨x,mem_sdiff.mpr ⟨D.inside i hi hx,fun h => hnb (D.lost_colour h)⟩,hx⟩

theorem switch (k : ℕ) (low : Lower (OrderStates r) k) (b : Bool) :
    k + (D.chosen b).card ≤ D.S.card := by
  let A := D.S \ D.lost b
  let B := (D.chosen b).image D.stop
  have sep : ∀ x ∈ A, ∀ y ∈ B, ¬r x y := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hno⟩ := mem_sdiff.mp hx
    exact hno (D.memLost.mpr ⟨i,hi,(D.ancestors i (mem_filter.mp hi).1 x hs).mp hxy⟩)
  have cov : ∀ v, (∃ x ∈ A, r x v) ∨ (∃ y ∈ B, r v y) := by
    intro v
    have fromHub (i) (hi : i ∈ D.hubs) (h : i ∉ D.chosen b) (all : ∀ p ∈ D.ports i, r p v) :
        ∃ x ∈ A, r x v := by
      obtain ⟨x,hx,hp⟩ := D.has_remaining b i hi h
      exact ⟨x,hx,all _ hp⟩
    rcases D.classify v with hv|⟨s,hs,hsv,hn⟩|⟨i,hi,hup,hdown⟩|⟨i,hi,j,hj,hne,hi',hj'⟩
    · by_cases h : v ∈ D.lost b
      · obtain ⟨i,hi,hp⟩ := D.memLost.mp h
        exact Or.inr ⟨_,mem_image_of_mem _ hi,(D.ancestors _ (mem_filter.mp hi).1 v hv).mpr hp⟩
      · exact Or.inl ⟨v,mem_sdiff.mpr ⟨hv,h⟩,D.refl _⟩
    · have h : s ∉ D.lost b := by
        intro hl
        obtain ⟨i,hi,hp⟩ := D.memLost.mp hl
        exact hn _ (mem_filter.mp hi).1 hp
      exact Or.inl ⟨s,mem_sdiff.mpr ⟨hs,h⟩,hsv⟩
    · by_cases h : i ∈ D.chosen b
      · exact Or.inr ⟨_,mem_image_of_mem _ h,hdown (mem_filter.mp h).1⟩
      · exact Or.inl (fromHub i hi h hup)
    · by_cases h : i ∈ D.chosen b
      · have hn : j ∉ D.chosen b :=
          fun hy => hne ((mem_filter.mp h).2.trans (mem_filter.mp hy).2.symm)
        exact Or.inl (fromHub j (D.sub hj) hn hj')
      · exact Or.inl (fromHub i (D.sub hi) h hi')
  have hn := low.le (order_cover D.refl D.trans A B sep cov)
  have hA : A.card + (D.lost b).card = D.S.card := card_sdiff_add_card_eq_card (D.lost_sub b)
  have hB : B.card ≤ (D.chosen b).card := card_image_le
  rw [D.cost] at hA
  omega

theorem both (k : ℕ) (low : Lower (OrderStates r) k) :
    2*k+D.propose.card ≤ 2*D.S.card := by
  have h1 := D.switch k low true
  have h2 := D.switch k low false
  have h3 := card_filter_add_card_filter_not (s:=D.propose) (fun i => D.ccol i = true)
  have he : (D.propose.filter fun i => ¬ D.ccol i = true) = D.chosen false := by
    ext i
    simp [chosen]
  rw [he] at h3
  change (D.chosen true).card + (D.chosen false).card = _ at h3
  omega
end View

end Hex
