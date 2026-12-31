import CubeBound

namespace Screening.Cube
open Finset
open scoped symmDiff
abbrev Pairs := Finset (V × V)

def slice (U : V) (P : Pairs) (D : V) :=
  U.powerset.filter fun x => (x,x ∆ D) ∈ P

def Joined (k : ℕ) (P : Pairs) :=
  ∀ a ∈ P, ∀ b ∈ P, Touch k a.1 a.2 b.1 b.2

theorem clique (U : V) (P : Pairs)
    (sub : P ⊆ U.powerset ×ˢ U.powerset) (h : Joined U.card P) :
    (P.card : ℚ) ≤ z^3 * (3987/1000 : ℚ)^U.card := by
  let g (D : V) := (slice U P D).image (fun x => (x,x ∆ D))
  have cover : P ⊆ U.powerset.biUnion g := by
    rintro ⟨x,y⟩ m
    obtain ⟨p,q⟩ := mem_product.mp (sub m)
    have u := inside (mem_powerset.mp p) (mem_powerset.mp q)
    refine mem_biUnion.mpr ⟨x ∆ y,mem_powerset.mpr u,
      mem_image.mpr ⟨x,mem_filter.mpr ⟨p,?_⟩,?_⟩⟩
    · simpa only [symmDiff_symmDiff_cancel_left] using m
    · simp only [symmDiff_symmDiff_cancel_left]
  have bound : P.card ≤ ∑ D ∈ U.powerset, (slice U P D).card :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  apply (Nat.cast_le.mpr bound).trans
  rw [Nat.cast_sum]
  exact total U (slice U P) (fun _ _ => ⟨filter_subset ..,fun _ p _ q =>
    h _ (mem_filter.mp p).2 _ (mem_filter.mp q).2⟩)

theorem holes (U : V) (C : Family) (ch : C ⊆ U.powerset) (P : Pairs)
    (sub : P ⊆ C ×ˢ C) (h : ∀ a ∈ P, 2*U.card < 3*d a.1 a.2) :
    (P.card : ℚ) ≤ (C.card : ℚ) * (19/10 : ℚ)^U.card := by
  let F := U.powerset.filter (fun x => 2*U.card < 3*x.card)
  let tr (p : V × V) := (p.1,p.1 ∆ p.2)
  have inj : Set.InjOn tr ↑P := by
    intro x _ y _ e
    have a := congrArg tr e
    simpa [tr,symmDiff_symmDiff_cancel_left] using a
  have s : P.image tr ⊆ C ×ˢ F := by
    intro x m
    obtain ⟨⟨a,b⟩,p,rfl⟩ := mem_image.mp m
    obtain ⟨qa,qb⟩ := mem_product.mp (sub p)
    have s := inside (mem_powerset.mp (ch qa)) (mem_powerset.mp (ch qb))
    exact mem_product.mpr ⟨qa,mem_filter.mpr ⟨mem_powerset.mpr s,h _ p⟩⟩
  have b := card_le_card s
  rw [card_image_of_injOn inj,card_product] at b
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (farCount U) (by positivity)

/-- L lists the fully paid ordered pairs, counting both orientations.
The input condition on partly untested pairs is the induced-matching obstruction. -/
theorem cost (U : V) (C : Family) (ch : C ⊆ U.powerset) (L : Pairs)
    (dlen paid : ℕ) (b : dlen * L.card ≤ 2*paid)
    (j : Joined U.card ((C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧
      3*d p.1 p.2 ≤ 2*U.card ∧ p ∉ L))) :
    (dlen : ℚ) * ((C.card : ℚ) ^ 2 - (C.card : ℚ) - C.card * (19/10 : ℚ)^U.card -
      z^3*(3987/1000 : ℚ)^U.card) ≤ 2*paid := by
  let I := (C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧ 3*d p.1 p.2 ≤ 2*U.card ∧ p ∉ L)
  let H := (C ×ˢ C).filter (fun p => 2*U.card < 3*d p.1 p.2)
  let K := C.image (fun x => (x,x))
  have q : C ×ˢ C ⊆ K ∪ H ∪ I ∪ L := by
    rintro ⟨x,y⟩ m
    by_cases l : (x,y) ∈ L
    · exact mem_union_right _ l
    apply mem_union_left
    by_cases a : x = y
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,(mem_product.mp m).1,rfl⟩))
    rcases le_or_gt (3*d x y) (2*U.card) with t|t
    · exact mem_union_right _ (mem_filter.mpr ⟨m,a,t,l⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,t⟩))
  have p := card_le_card q
  rw [card_product] at p
  have k : K.card ≤ C.card := card_image_le
  have n : C.card*C.card ≤ C.card + H.card + I.card + L.card := by
    have := card_union_le (K ∪ H ∪ I) L
    have := card_union_le (K ∪ H) I
    have := card_union_le K H
    omega
  have ci : I ⊆ U.powerset ×ˢ U.powerset := by
    intro x m
    obtain ⟨r,s⟩ := mem_product.mp (mem_filter.mp m).1
    exact mem_product.mpr ⟨ch r,ch s⟩
  have h := holes U C ch H (filter_subset ..) (fun _ t => (mem_filter.mp t).2)
  have v := clique U I ci j
  have u := (Nat.cast_le (α := ℚ)).mpr n
  have w := (Nat.cast_le (α := ℚ)).mpr b
  push_cast at u w
  apply le_trans _ w
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h,v,u]
end Screening.Cube
