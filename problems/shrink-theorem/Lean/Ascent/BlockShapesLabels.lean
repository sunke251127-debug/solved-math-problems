import Ascent.BlockShapesCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Ascent.BlockInsertion

/-- The block fiber for one actual set of lower labels. -/
structure LabelledBlock (S : Finset Nat) (M : Nat) (w : List Nat) : Prop where
  head : w.head? = some M
  support : ∀ x, x ∈ w ↔ x ∈ S ∨ x = M
  compact : w.IsChain (· ≠ ·)
  avoids : AvoidsABA w

theorem ascents_strictMono_map {f : Nat → Nat} (hf : StrictMono f) (w : List Nat) :
    ascents (w.map f) = ascents w := by
  have hs (s : List Nat) (a : Nat) : risesFrom (f a) (s.map f) = risesFrom a s := by
    induction s generalizing a with
    | nil => rfl
    | cons x s ih => simp [risesFrom,hf.lt_iff_lt,ih]
  cases w <;> simp [ascents,hs]

theorem labelled_map_iff {S : Finset Nat} {M : Nat} (hS : ∀ x ∈ S, x < M) (v : List Nat) :
    LabelledBlock S M (v.map (recordLabel S M)) ↔ IsBlockShape S.card v := by
  let f := recordLabel S M
  have hm : StrictMono f := recordLabel_strictMono hS
  have hM : f S.card = M := by simpa [f] using recordLabel_high S M 0
  have hiff (i : Nat) : f i ∈ S ∨ f i = M ↔ i ≤ S.card := by
    constructor
    · rintro (h|h)
      · have := hS _ h
        exact (hm.le_iff_le.mp (by omega))
      · exact Nat.le_of_eq (hm.injective (h.trans hM.symm))
    · intro hi
      by_cases hlt : i < S.card
      · left
        simp [f,recordLabel,hlt]
      · exact Or.inr ((congrArg f (show i = S.card by omega)).trans hM)
  have hhead : (v.map f).head? = some M ↔ v.head? = some S.card := by
    cases v with
    | nil => simp
    | cons x w => simp [← hM,hm.injective.eq_iff]
  have hc : (v.map f).IsChain (· ≠ ·) ↔ v.IsChain (· ≠ ·) := by
    simp [List.isChain_map,hm.injective.eq_iff]
  constructor
  · intro h
    refine ⟨hhead.mp h.head,?_,hc.mp h.compact,(avoidsABA_map_iff hm v).mp h.avoids⟩
    intro i
    have hs := (h.support (f i)).trans (hiff i)
    simpa [f,hm.injective.eq_iff] using hs
  · intro h
    refine ⟨hhead.mpr h.head,?_,hc.mpr h.compact,(avoidsABA_map_iff hm v).mpr h.avoids⟩
    intro y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact (hiff i).mpr ((h.support i).mp hi)
    · intro hy
      have hr : y ∈ Set.range f := (recordLabel_range S M y).mpr (hy.imp_right (fun he => Nat.le_of_eq he.symm))
      obtain ⟨i,rfl⟩ := hr
      exact List.mem_map.mpr ⟨i,(h.support i).mpr ((hiff i).mp hy),rfl⟩

noncomputable def labelledSet (S : Finset Nat) (M l k : Nat) : Finset (List Nat) :=
  (shapeSet S.card l k).image (List.map (recordLabel S M))

theorem mem_labelledSet {S : Finset Nat} {M l k : Nat} {w : List Nat}
    (hS : ∀ x ∈ S, x < M) :
    w ∈ labelledSet S M l k ↔ LabelledBlock S M w ∧ w.length = l ∧ ascents w = k := by
  have hm := recordLabel_strictMono hS
  constructor
  · intro hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h,hl,hk⟩ := mem_shapeSet.mp hv
    exact ⟨(labelled_map_iff hS v).mpr h,by simpa using hl,(ascents_strictMono_map hm v).trans hk⟩
  · rintro ⟨h,hl,hk⟩
    have hr : ∀ x ∈ w, x ∈ Set.range (recordLabel S M) := fun x hx =>
      (recordLabel_range S M x).mpr (((h.support x).mp hx).imp_right (fun he => Nat.le_of_eq he.symm))
    obtain ⟨v,rfl⟩ := (exists_map_iff w).mpr hr
    exact Finset.mem_image.mpr ⟨v,mem_shapeSet.mpr ⟨(labelled_map_iff hS v).mp h,
      by simpa using hl,by simpa [ascents_strictMono_map hm] using hk⟩,rfl⟩

theorem labelledSet_card {S : Finset Nat} {M : Nat} (hS : ∀ x ∈ S, x < M) (l k : Nat) :
    (labelledSet S M l k).card = coefficient S.card l k := by
  rw [labelledSet,Finset.card_image_of_injective _ (List.map_injective_iff.mpr
    (recordLabel_strictMono hS).injective),coefficient_eq_card]

/-- Choosing d labels from the b currently available ones gives the binomial factor in (3). -/
theorem block_fiber_count {T : Finset Nat} {M : Nat} (hT : ∀ x ∈ T, x < M) (d l k : Nat) :
    ((T.powersetCard d).biUnion (fun S => labelledSet S M l k)).card =
      T.card.choose d * coefficient d l k := by
  have small {S : Finset Nat} (hs : S ∈ T.powersetCard d) :
      ∀ x ∈ S, x < M := fun x hx => hT x ((Finset.mem_powersetCard.mp hs).1 hx)
  have disj : (↑(T.powersetCard d) : Set (Finset Nat)).PairwiseDisjoint
      (fun S => labelledSet S M l k) := by
    intro S hs U hu hne
    apply Finset.disjoint_left.mpr
    intro w hsw huw
    have h₁ := ((mem_labelledSet (small hs)).mp hsw).1
    have h₂ := ((mem_labelledSet (small hu)).mp huw).1
    apply hne
    ext x
    by_cases hm : x = M
    · have hns : x ∉ S := fun h => by have := small hs x h; omega
      have hnu : x ∉ U := fun h => by have := small hu x h; omega
      simp [hns,hnu]
    · simpa [hm] using (h₁.support x).symm.trans (h₂.support x)
  rw [Finset.card_biUnion disj]
  calc
    _ = ∑ _S ∈ T.powersetCard d, coefficient d l k := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [labelledSet_card (small hS), (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp [Finset.card_powersetCard]

end Ascent.BlockInsertion
