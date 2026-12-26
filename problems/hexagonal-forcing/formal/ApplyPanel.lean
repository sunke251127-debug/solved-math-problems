import Panel

namespace Hex
open Finset
variable {V C : Type} [DecidableEq V] {r : V → V → Prop}
namespace Panel

theorem apply_switch {D : Panel C V r} {P : Finset C}
    (plan : D.Plan P) {k : ℕ} (low : Lower (OrderStates r) k) :
    2*k + P.card ≤ 2*D.S.card := by
  classical
  have ex (i : C) : ∃ w, i ∈ P →
      (∀ a ∈ D.S, r a w ↔ a ∈ D.src i) ∧
      (∀ x ∈ D.mid i, r x w) ∧ ∀ y ∈ D.snk i, ¬Shares D.snk y → r y w := by
    by_cases h : i ∈ P
    · obtain ⟨w,hw⟩ := controls plan i h
      exact ⟨w,fun _ => hw⟩
    · exact ⟨D.tip i,fun hp => (h hp).elim⟩
  choose w hw using ex
  obtain ⟨u,v,peq,opp,diff⟩ := split_signs D P
  have from_area (i x) (hx : x ∈ D.mid i ∨ x ∈ D.snk i) (hs : i ∈ P → r x (w i)) :
      (∃ s ∈ D.S, r s x ∧ ∀ j ∈ P, s ∉ D.src j) ∨
      (∃ j ∈ D.hubs, (∀ p ∈ D.src j, r p x) ∧ (j ∈ P → r x (w j))) ∨
      (∃ a ∈ P, ∃ b ∈ P, u a ≠ u b ∧ (∀ p ∈ D.src a, r p x) ∧
        ∀ p ∈ D.src b, r p x) := by
    by_cases f : i ∈ D.hubs
    · exact Or.inr (Or.inl ⟨i,f,D.hubSource i f x hx,hs⟩)
    · obtain ⟨s,si,sx⟩ := D.localSource i x hx
      exact Or.inl ⟨s,D.ssub _ si,sx,fun j hj sj => f (plan.free j hj s sj i si).1⟩
  have result : Nonempty {A : View C V r // A.S = D.S ∧ A.propose = P} := by
    refine ⟨⟨{
      refl := D.refl
      trans := D.trans
      S := D.S
      hubs := D.hubs
      propose := P
      sub := plan.sub
      ports := D.src
      stop := w
      ccol := u
      scol := v
      inside := fun i _ => D.ssub i
      size := fun i hi => D.srcTwo i (plan.sub hi)
      privatePorts := fun i hi j hj a ai aj => ((plan.free i hi a ai j aj).2 hj).symm
      eqcol := peq
      split := opp
      ancestors := fun i hi => (hw i hi).1
      classify := ?_ },rfl,rfl⟩⟩
    intro x
    rcases D.cover x with h | ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl h
    · right
      by_cases sh : Shares D.snk x
      · obtain ⟨a,b,ha,hb,ne⟩ := diff x sh
        by_cases ap : a ∈ P
        · by_cases bp : b ∈ P
          · exact Or.inr (Or.inr ⟨a,ap,b,bp,ne,
              D.hubSource a (plan.sub ap) _ (Or.inr ha),
              D.hubSource b (plan.sub bp) _ (Or.inr hb)⟩)
          · exact from_area b _ (Or.inr hb) (fun h' => (bp h').elim)
        · exact from_area a _ (Or.inr ha) (fun h' => (ap h').elim)
      · exact from_area i _ (Or.inr h) (fun hi => (hw i hi).2.2 _ h sh)
    · exact Or.inr (from_area i _ (Or.inl h) (fun hi => (hw i hi).2.1 _ h))
  obtain ⟨A,hs,hp⟩ := result
  rw [← hs,← hp]
  exact A.both _ low

end Panel
end Hex
