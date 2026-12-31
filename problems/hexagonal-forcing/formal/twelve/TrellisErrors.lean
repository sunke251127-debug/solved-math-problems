import TrellisFull

/-! An erased reply has a known location. A wrong reply of unknown location can be any natural number. Equal probe indices still correspond to distinct observations. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

variable {S : Finset ℕ} {q : ℕ → ℕ} {r s : ℕ}

def PossibleWord (S : Finset ℕ) (signal : ℕ → ℕ)
    (E : Finset ℕ) (word : ℕ → ℕ) (s : ℕ) :=
  ∃ F : Finset ℕ, F.card≤s ∧
    ∀ k ∈ S, k ∉ E → k ∉ F → word k=signal k

def Recoverable (S : Finset ℕ) (q : ℕ → ℕ) (r s : ℕ) :=
  ∀ (i j : Fin 5) E word, (E : Finset ℕ).card≤r →
    PossibleWord S (readout i ∘ q) E word s → PossibleWord S (readout j ∘ q) E word s → i=j

def differing (S : Finset ℕ) (f g : ℕ → ℕ) :=
  S.filter (fun k => f k≠g k)

theorem distance_eq (S : Finset ℕ) (q : ℕ → ℕ) (i j : Fin 5) :
    dist (S.val.map q) i j=(differing S (readout i ∘ q) (readout j ∘ q)).card := by
  unfold dist
  rw [Multiset.map_map]
  change (∑ k ∈ S, hit i j (q k))=_
  rw [differing,card_eq_sum_ones,sum_filter]
  refine sum_congr rfl ?_
  intro k _
  simp only [hit,Function.comp_apply]
  split_ifs <;> omega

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

theorem robust :
    Recoverable S q r s ↔ ApartBy (r+2*s+1) (S.val.map q) := by
  constructor
  · intro a i j d
    rw [distance_eq]
    by_contra! h
    obtain ⟨E,w,e,f,g⟩ := (ambiguity (S:=S) (r:=r) (s:=s) (readout i ∘ q) (readout j ∘ q)).mpr (by omega)
    exact d (a _ _ _ _ e f g)
  intro a i j E w e f g
  by_contra h
  have k := a i j h
  rw [distance_eq] at k
  have := (ambiguity (r:=r) (readout i ∘ q) (readout j ∘ q)).mp ⟨E,w,e,f,g⟩
  omega

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
