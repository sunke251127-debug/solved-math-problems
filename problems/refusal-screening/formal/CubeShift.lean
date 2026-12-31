import CubeProduct

namespace Screening.Cube
open Finset
open scoped symmDiff
variable {U x y z D : V} {A : Family}

lemma inside (a : x ⊆ U) (b : y ⊆ U) : x ∆ y ⊆ U :=
  symmDiff_subset_union.trans (union_subset a b)

lemma tri (x y z : V) : d x z ≤ d x y + d y z :=
  (card_le_card (show x ∆ z ⊆ (x ∆ y) ∪ (y ∆ z) from symmDiff_triangle x y z)).trans
    (card_union_le ..)

lemma cancel (x y z : V) : (x ∆ y) ∆ (x ∆ z) = y ∆ z := by
  rw [symmDiff_comm x y, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

lemma rot (x y z : V) : (x ∆ z) ∆ (y ∆ z) = x ∆ y := by
  rw [symmDiff_comm x z,symmDiff_comm y z,cancel]

lemma perimeter (a : x ⊆ U) (b : y ⊆ U) (c : z ⊆ U) :
    d x y + d x z + d y z ≤ 2 * U.card := by
  let P := x ∆ y
  let Q := x ∆ z
  have h : P ∪ Q ⊆ U := union_subset (inside a b) (inside a c)
  have e : (P ∆ Q) = (P ∪ Q) \ (P ∩ Q) := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    grind
  have t : P ∩ Q ⊆ P ∪ Q := inter_subset_left.trans subset_union_left
  have g : d y z = (P ∪ Q).card - (P ∩ Q).card := by
    rw [← card_sdiff_of_subset t,← e]
    exact congrArg Finset.card (cancel x y z).symm
  have l : d x y + d x z = (P ∪ Q).card + (P ∩ Q).card :=
    (card_union_add_card_inter P Q).symm
  have := card_le_card h
  have := card_le_card t
  omega

theorem noTriple (a : x ⊆ U) (b : y ⊆ U) (c : z ⊆ U) :
    3 * d x y ≤ 2 * U.card ∨ 3 * d x z ≤ 2 * U.card ∨ 3 * d y z ≤ 2 * U.card := by
  have := perimeter a b c
  omega

def Touch (k : ℕ) (x y z w : V) : Prop :=
  3 * d x z ≤ 2*k ∨ 3 * d x w ≤ 2*k ∨
  3 * d y z ≤ 2*k ∨ 3 * d y w ≤ 2*k

lemma mask (s : D ⊆ U) :
    ∃ w ⊆ U, 2*U.card ≤ 2*w.card + D.card + 1 ∧
      2*U.card ≤ 2*(D ∆ w).card + D.card + 1 := by
  obtain ⟨B,sb,bc⟩ := exists_subset_card_eq (Nat.div_le_self D.card 2)
  have eq : D ∆ (U \ B) = U \ (D \ B) := by
    ext i
    have r : i ∈ B → i ∈ D := @sb i
    have t : i ∈ D → i ∈ U := @s i
    simp only [mem_symmDiff,mem_sdiff]
    grind
  have u : D \ B ⊆ U := sdiff_subset.trans s
  refine ⟨U \ B,sdiff_subset,?_⟩
  rw [eq,card_sdiff_of_subset (sb.trans s),card_sdiff_of_subset u,card_sdiff_of_subset sb]
  have := card_le_card s
  omega

def Group (U D : V) (A : Family) : Prop :=
  A ⊆ U.powerset ∧ ∀ x ∈ A, ∀ y ∈ A, Touch U.card x (x ∆ D) y (y ∆ D)

theorem translate (s : D ⊆ U) (g : Group U D A) :
    ∃ B ⊆ U.powerset, B.card = A.card ∧
    ∀ x ∈ A, ∀ z ∈ B, 2*U.card ≤ 6*d x z + 3*D.card + 3 := by
  obtain ⟨w,ws,h1,h2⟩ := mask s
  refine ⟨A.image (fun y => y ∆ w),?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (inside (mem_powerset.mp (g.1 hy)) ws)
  · apply card_image_of_injOn
    intro x _ y _ eq
    have q := congrArg (fun a : V => a ∆ w) eq
    simpa only [symmDiff_symmDiff_cancel_right] using q
  · intro x hx z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have a := tri y x (y ∆ w)
    have b := tri (y ∆ D) x (y ∆ w)
    have c := g.2 x hx y hy
    unfold Touch at c
    unfold d at a b c ⊢
    rw [symmDiff_symmDiff_cancel_left,symmDiff_comm y x] at a
    rw [cancel,symmDiff_comm (y ∆ D) x] at b
    have eq : (x ∆ D) ∆ y = x ∆ (y ∆ D) := by
      rw [symmDiff_assoc,symmDiff_comm D y]
    rw [rot, eq] at c
    omega
end Screening.Cube
