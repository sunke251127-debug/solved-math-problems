import DirectCount
import QuarticClass

/-! One representative per ordinary class, plus the reflection
of precisely those representatives with no mirrored symmetry. -/
namespace Hex.Honey.Grow
open Quartic Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def otherHand (S : Stock) := S.filter (fun X => !mirrorMark X)
abbrev Cards (S : Stock) := ↥(S.toFinset)
abbrev Twins (S : Stock) := Cards S ⊕ Cards (otherHand S)

def directFamily (S : Stock) : Twins S → Finset Pt
  | .inl i => i.val.toFinset
  | .inr i => reversed i.val.toFinset

namespace Analysis
variable {P : Finset Pt → Prop} {S : Stock} {n f h : ℕ} (p : Analysis P S n f h)

theorem card_mem (i : Cards S) : i.val ∈ S := List.mem_toFinset.mp i.property

theorem extra_mem (i : Cards (otherHand S)) :
    i.val ∈ S ∧ mirrorMark i.val=false := by
  obtain ⟨x,y⟩ := List.mem_filter.mp (card_mem i)
  exact ⟨x,by simpa using y⟩

include p

theorem extra_separate (i : Cards S) (j : Cards (otherHand S))
    (u : Direct i.val.toFinset (reversed j.val.toFinset)) : False := by
  obtain ⟨b,c⟩ := extra_mem j
  have v : ParityMotion true i.val.toFinset j.val.toFinset :=
    u.trans (reversed_by _).symm
  rw [p.unique _ (card_mem i) _ b v.congruent] at v
  exact Bool.false_ne_true (c.symm.trans ((p.mirror_iff b).mpr v))

theorem direct_separate (i j : Twins S) (u : Direct (directFamily S i) (directFamily S j)) :
    i=j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have w : i=j := Subtype.ext (p.unique _ (card_mem i) _ (card_mem j) u.congruent)
      rw [w]
    | inr j => exact (p.extra_separate i j u).elim
  | inr i =>
    cases j with
    | inl j => exact (p.extra_separate j i u.symm).elim
    | inr j =>
      have w : i=j := Subtype.ext (p.unique _ (extra_mem i).1 _ (extra_mem j).1
        (((reversed_by _).congruent.trans u.congruent).trans (reversed_by _).symm.congruent))
      rw [w]

theorem direct_cover (A : Finset Pt) (a : P A) :
    ∃ i : Twins S, Direct (directFamily S i) A := by
  obtain ⟨X,x,e⟩ := p.cover A a
  let i : Cards S := ⟨X,List.mem_toFinset.mpr x⟩
  obtain ⟨g,v⟩ := Congruent.pose_iff.mp e
  cases b : g.mirror with
  | false => exact ⟨.inl i,g,b,v⟩
  | true =>
    have q : ParityMotion true X.toFinset A := ⟨g,b,v⟩
    cases c : mirrorMark X with
    | true => exact ⟨.inl i,((p.mirror_iff x).mp c).trans q⟩
    | false =>
      have z : X ∈ otherHand S := List.mem_filter.mpr ⟨x,by simp [c]⟩
      exact ⟨.inr ⟨X,List.mem_toFinset.mpr z⟩,(reversed_by _).symm.trans q⟩

theorem direct_count : DirectCount P (2*n-f) := by
  refine DirectCount.from_type (directFamily S) p.moves ?_ p.direct_separate p.direct_cover ?_
  · rintro (i|i)
    · exact (p.sound _ (card_mem i)).1
    exact p.moves (reversed_by _).congruent (p.sound _ (extra_mem i).1).1
  change Fintype.card (Cards S ⊕ Cards (otherHand S))=_
  simp only [Cards,Fintype.card_sum,Fintype.card_coe,otherHand,
    List.toFinset_card_of_nodup p.fresh,List.toFinset_card_of_nodup (p.fresh.filter _)]
  have y := (List.filter_append_perm mirrorMark S).length_eq
  rw [List.length_append] at y
  have := p.length
  have := p.mirrorCount
  omega

end Analysis
end Hex.Honey.Grow
