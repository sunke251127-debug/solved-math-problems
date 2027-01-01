import GaugeSet

/-! Finite erasure and substitution channels. Local copy of the general argument from TrellisErrors to keep incompatible geometric imports disjoint. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests.Channel
variable {S : Finset ℕ} {r s : ℕ}
def PossibleWord (S : Finset ℕ) (signal : ℕ → ℕ)
    (E : Finset ℕ) (word : ℕ → ℕ) (s : ℕ) :=
  ∃ F : Finset ℕ, F.card≤s ∧
    ∀ k ∈ S, k ∉ E → k ∉ F → word k=signal k

def differing (S : Finset ℕ) (f g : ℕ → ℕ) :=
  S.filter (fun k => f k≠g k)

theorem portion (n : ℕ) (S : Finset ℕ) : ∃ U ⊆ S, U.card=min n S.card := by
  induction S using Finset.induction_on generalizing n with
  | empty => exact ⟨∅,Subset.rfl,by simp⟩
  | @insert a s g ih =>
    cases n with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ n =>
      obtain ⟨U,p,t⟩ := ih n
      refine ⟨insert a U,insert_subset_insert a p,?_⟩
      rw [card_insert_of_notMem (show a ∉ U from fun h => g (p h)),card_insert_of_notMem g,t]
      omega

theorem ambiguity (i j : ℕ → ℕ) :
    (∃ E word, (E : Finset ℕ).card≤r ∧ PossibleWord S i E word s ∧
      PossibleWord S j E word s) ↔ (differing S i j).card≤r+2*s := by
  constructor
  · rintro ⟨E,w,e,⟨F,f,p⟩,G,g,t⟩
    have l : differing S i j ⊆ E ∪ F ∪ G := by
      intro k u
      obtain ⟨h,a⟩ := mem_filter.mp u
      by_contra n
      simp only [mem_union,not_or] at n
      exact a ((p k h n.1.1 n.1.2).symm.trans (t k h n.1.1 n.2))
    have := card_le_card l
    have := card_union_le E F
    have := card_union_le (E ∪ F) G
    omega
  intro h
  let D := differing S i j
  obtain ⟨E,u,e⟩ := portion r D
  obtain ⟨F,v,f⟩ := portion s (D \ E)
  let G := (D \ E) \ F
  have d : (D \ E).card=D.card-E.card := card_sdiff_of_subset u
  have b : G.card=(D \ E).card-F.card := card_sdiff_of_subset v
  change D.card≤r+2*s at h
  refine ⟨E,fun k => if k ∈ F then j k else i k,
    by omega,⟨F,by omega,fun k _ _ m => if_neg m⟩,G,by omega,?_⟩
  intro k l a z
  dsimp only
  split
  · rfl
  next t =>
    by_contra m
    have y : k ∈ D := mem_filter.mpr ⟨l,m⟩
    exact z (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨y,a⟩,t⟩)

end Forests.Channel
end Hex.Honey
