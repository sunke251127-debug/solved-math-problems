import PulseRow
import PulseRecover

/-! A pair of letters in {0,4,6,7} is determined, as a multiset,
by its sum. In the two differences g-h and g-hᵣ precisely one of
the differences can be nonzero in each mirror pair. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h : ℕ → ℤ}

def letter (a : ℤ) := a=0 ∨ a=4 ∨ a=6 ∨ a=7

structure Sparse (n : ℕ) (g : ℕ → ℤ) : Prop extends Small n g where
  letters : ∀ i, i≤n → letter (g i)

theorem letter_unique {a b c d : ℤ} (p : letter a) (q : letter b)
    (r : letter c) (s : letter d) (e : a+b=c+d) : a=c ∨ a=d := by
  unfold letter at *
  omega

theorem pair_bound {J : Finset ℕ} (u : Small n g) (f : ∀ i ∈ J, 2*i<n)
    (b : ∀ i ∈ J, 4≤foldAt n g i) :
    J.card≤3 ∧ (J.card=3 → ∀ i ∈ J, foldAt n g i=4) := by
  let K := J.image fun i => n-i
  have d : Disjoint J K := by
    refine disjoint_left.mpr ?_
    intro i e z
    obtain ⟨j,t,w⟩ := mem_image.mp z
    have := f i e
    have := f j t
    omega
  have a : J ∪ K ⊆ sites n := by
    intro i e
    rw [in_sites]
    rcases mem_union.mp e with y|y
    · have := f i y
      omega
    obtain ⟨j,_,rfl⟩ := mem_image.mp y
    exact Nat.sub_le _ _
  have m : ∑ i ∈ J, foldAt n g i=∑ i ∈ J ∪ K, g i := by
    rw [sum_union d,show K=J.image (fun i => n-i) from rfl,sum_image]
    · simp [foldAt,sum_add_distrib]
    intro i e j y q
    have := f i e
    have := f j y
    dsimp at q
    omega
  have y : ∑ i ∈ J, foldAt n g i≤12 := by
    rw [m]
    exact (sum_le_sum_of_subset_of_nonneg a fun i e _ => u.pos _ (in_sites.mp e)).trans u.total
  have w := sum_le_sum b
  have z : ∑ _i ∈ J, (4:ℤ)=(J.card:ℤ)*4 := by simp
  constructor
  · omega
  intro l i e
  exact ((sum_eq_sum_iff_of_le b).mp (by omega) i e).symm

theorem pair_disjoint (u : Sparse n g) (v : Sparse n h)
    (e : ∀ i, i≤n → foldAt n g i=foldAt n h i) :
    Disjoint (wing n (g-h)) (wing n (g-rev n h)) := by
  refine disjoint_left.mpr ?_
  intro i p q
  obtain ⟨x,y⟩ := in_wing.mp p
  have z := (in_wing.mp q).2
  have l : i≤n := by omega
  have := letter_unique (u.letters i l) (u.letters _ (Nat.sub_le n i))
    (v.letters i l) (v.letters _ (Nat.sub_le n i)) (e i l)
  simp only [Pi.sub_apply,rev] at y z
  omega

theorem asymmetric_weight (u : Sparse n g) (v : Sparse n h)
    (e : ∀ i, i≤n → foldAt n g i=foldAt n h i)
    (t : i ∈ wing n (g-h) ∪ wing n (g-rev n h)) :
    2*i<n ∧ 4≤foldAt n g i := by
  simp only [mem_union,in_wing,Pi.sub_apply,rev] at t
  have l : i≤n := by omega
  have z := e i l
  have a := u.letters i l
  have b := u.letters _ (Nat.sub_le n i)
  have c := v.pos i l
  have d := v.pos _ (Nat.sub_le n i)
  unfold foldAt at *
  unfold letter at *
  omega

theorem diff_unit {a b c d : ℤ} (x : letter a) (y : letter c) (u : 0≤b) (v : 0≤d)
    (t : a+b=4) (s : c+d=4) (h : a-c≠0) : a-c=4 ∨ a-c= -4 := by
  unfold letter at *
  omega

end Hex.Honey.Radial