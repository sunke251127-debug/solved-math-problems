import Switch
import Colour
/-! Building a simultaneous switch directly from local order data and a rooted
incidence tree. The construction chooses both the signs and the stopping vertices. -/
namespace Hex
open Finset

variable {V C : Type} [DecidableEq V] {r : V → V → Prop}
def Shares (ends : C → Finset V) (x : V) :=
  ∃ i j, i ≠ j ∧ x ∈ ends i ∧ x ∈ ends j

structure Panel (C V : Type) [DecidableEq V] (r : V → V → Prop) where
  refl : ∀ x, r x x
  trans : ∀ x y z, r x y → r y z → r x z
  tree : Incidence C V
  S : Finset V
  T : Finset V
  dis : Disjoint S T
  hubs : Finset C
  src : C → Finset V
  snk : C → Finset V
  mid : C → Finset V
  ssub : ∀ i, src i ⊆ S
  tsub : ∀ i, snk i ⊆ T
  link : ∀ i, tree.touch i = src i ∪ snk i
  cover : ∀ x, x ∈ S ∨ (∃ i, x ∈ snk i) ∨ (∃ i, x ∈ mid i)
  localSource : ∀ i v, v ∈ mid i ∨ v ∈ snk i → ∃ s ∈ src i, r s v
  srcTwo : ∀ i ∈ hubs, (src i).card=2
  snkTwo : ∀ i ∈ hubs, (snk i).card=2
  hubSource : ∀ i ∈ hubs, ∀ v, v ∈ mid i ∨ v ∈ snk i → ∀ s ∈ src i, r s v
  -- The node directly before the two sinks in a four-terminal region.
  tip : C → V
  tipSources : ∀ i ∈ hubs, ∀ s ∈ S, r s (tip i) ↔ s ∈ src i
  belowTip : ∀ i ∈ hubs, ∀ v ∈ mid i, r v (tip i)
  aboveTip : ∀ i ∈ hubs, ∀ v ∈ snk i, r (tip i) v
  soleSink : ∀ i ∈ hubs, ∀ v ∈ snk i, ¬Shares snk v → ∀ s ∈ S, r s v → s ∈ src i

namespace Panel
variable (D : Panel C V r)

structure Plan (P : Finset C) : Prop where
  sub : P ⊆ D.hubs
  free : ∀ i ∈ P, ∀ x ∈ D.src i, ∀ j, x ∈ D.src j → j ∈ D.hubs ∧ (j ∈ P → j=i)
  witness : ∀ i ∈ P, ∃ x ∈ D.snk i, Shares D.snk x

variable {D} {P : Finset C}
theorem controls (p : D.Plan P) (i : C) (hi : i ∈ P) :
    ∃ w, (∀ a ∈ D.S, r a w ↔ a ∈ D.src i) ∧
      (∀ x ∈ D.mid i, r x w) ∧ ∀ y ∈ D.snk i, ¬Shares D.snk y → r y w := by
  classical
  have hub := p.sub hi
  by_cases h : ∃ y ∈ D.snk i, ¬Shares D.snk y
  · obtain ⟨y,hy,ns⟩ := h
    refine ⟨y,fun a ha => ⟨D.soleSink i hub y hy ns a ha,
      D.hubSource i hub y (Or.inr hy) a⟩,
      fun x hx => D.trans _ _ _ (D.belowTip i hub _ hx) (D.aboveTip i hub y hy),?_⟩
    obtain ⟨z,hz,sh⟩ := p.witness i hi
    intro x hx nx
    by_cases he : x=y
    · exact he ▸ D.refl x
    have xz : x≠z := fun e => nx (e ▸ sh)
    have yz : y≠z := fun e => ns (e ▸ sh)
    have card : ({x,y,z}:Finset V).card = 3 := by simp [he,xz,yz]
    have big : ({x,y,z}:Finset V) ⊆ D.snk i := by
      simp only [insert_subset_iff,singleton_subset_iff];exact ⟨hx,hy,hz⟩
    have le := card_le_card big
    rw [card,D.snkTwo _ hub] at le
    omega
  · exact ⟨D.tip i,D.tipSources i hub,D.belowTip i hub,
      fun y hy ns => (h ⟨y,hy,ns⟩).elim⟩

theorem split_signs (D : Panel C V r) (P : Finset C) :
    ∃ u : C → Bool, ∃ v : V → Bool,
      (∀ i ∈ P, ∀ x ∈ D.src i, v x = u i) ∧
      (∀ i ∈ D.hubs, i ∉ P → ∀ b : Bool, ∃ s ∈ D.src i, v s ≠ b) ∧
      (∀ t, Shares D.snk t → ∃ i j, t ∈ D.snk i ∧ t ∈ D.snk j ∧ u i ≠ u j) := by
  classical
  have pick (i) (hi : i ∈ D.hubs) : ∃ x y, x ∈ D.src i ∧ y ∈ D.src i ∧ x ≠ y := by
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (D.srcTwo i hi)
    exact ⟨x,y,by simp [eq],by simp [eq],ne⟩
  choose left right hpair using pick
  have two (t) (ht : Shares D.snk t) :
      ∃ i j, i ≠ j ∧ t ∈ D.snk i ∧ t ∈ D.snk j := ht
  choose first second hs using two
  let sign := fun (i : C) (x : V) =>
    if x ∈ D.S then
      if hi : i ∈ D.hubs then decide (i ∉ P ∧ x = left i hi) else false
    else if ht : Shares D.snk x then decide (i = first x ht) else false
  obtain ⟨u,v,h⟩ := D.tree.parity sign
  refine ⟨u,v,?_,?_,?_⟩
  · intro i hi x hx
    have H := h i x (by rw [D.link];exact mem_union_left _ hx)
    have hzero : sign i x = false := by simp [sign,D.ssub i hx,hi]
    rw [hzero] at H
    revert H
    cases u i <;> cases v x <;> decide
  · intro i hi ni b
    obtain ⟨hl,hr,hne⟩ := hpair i hi
    have H := h i _ (by rw [D.link];exact mem_union_left _ hl)
    have G := h i _ (by rw [D.link];exact mem_union_left _ hr)
    by_contra! fail
    rw [fail _ hl] at H
    rw [fail _ hr] at G
    have N := H.symm.trans G
    simp [sign,D.ssub i hl,D.ssub i hr,hi,ni,Ne.symm hne] at N
  · intro t ht
    obtain ⟨neq,h1,h2⟩ := hs t ht
    have nS : t ∉ D.S := fun hn => disjoint_left.mp D.dis hn (D.tsub _ h1)
    refine ⟨first t ht,second t ht,h1,h2,?_⟩
    apply opposed (t:=v t)
    rw [h _ _ (by rw [D.link];exact mem_union_right _ h1),
        h _ _ (by rw [D.link];exact mem_union_right _ h2)]
    simp [sign,nS,ht,Ne.symm neq]
end Panel
end Hex
