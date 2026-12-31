import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Screening.Cube
open Finset
open scoped symmDiff
abbrev V := Finset ℕ
abbrev Family := Finset V
def d (x y : V) := (x ∆ y).card

variable {U x y D : V} {a : ℕ} {A B : Family}

def low (U : V) (A : Family) := U.powerset.filter fun x => x ∈ A
def high (U : V) (a : ℕ) (A : Family) := U.powerset.filter fun x => insert a x ∈ A

lemma split (ha : a ∉ U) (h : A ⊆ (insert a U).powerset) :
    A.card = (low U A).card + (high U a A).card := by
  have inj : Set.InjOn (fun u : V => insert a u) (↑(high U a A) : Set V) := by
    intro x hx y hy eq
    have hx' := mem_powerset.mp (mem_filter.mp hx).1
    have hy' := mem_powerset.mp (mem_filter.mp hy).1
    have q := congrArg (fun s : V => s.erase a) eq
    simpa [erase_insert (show a ∉ x from fun t => ha (hx' t)),
      erase_insert (show a ∉ y from fun t => ha (hy' t))] using q
  have sep : Disjoint (low U A) ((high U a A).image (insert a)) := by
    apply disjoint_left.mpr
    intro x hx h'
    have s := mem_powerset.mp (mem_filter.mp hx).1
    obtain ⟨y,_,rfl⟩ := mem_image.mp h'
    exact ha (s (mem_insert_self ..))
  have e : A = low U A ∪ (high U a A).image (insert a) := by
    ext x
    constructor
    · intro hx
      have z := h hx
      rw [powerset_insert] at z
      rcases mem_union.mp z with w|w
      · exact mem_union_left _ (mem_filter.mpr ⟨w,hx⟩)
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp w
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩)
    · intro z
      rcases mem_union.mp z with w|w
      · exact (mem_filter.mp w).2
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp w
        exact (mem_filter.mp hy).2
  exact (congrArg Finset.card e).trans (by rw [card_union_of_disjoint sep, card_image_of_injOn inj])

lemma eqbit (hx : a ∉ x) (hy : a ∉ y) :
    d (insert a x) (insert a y) = d x y := by
  unfold d
  congr 1
  ext b
  by_cases h : b = a
  · subst b; simp [mem_symmDiff,hx,hy]
  · simp [mem_symmDiff,h]

lemma diffbit (hx : a ∉ x) (hy : a ∉ y) :
    d x (insert a y) = d x y + 1 := by
  have r : x ∆ (insert a y) = insert a (x ∆ y) := by
    ext b
    by_cases h : b = a
    · subst b; simp [mem_symmDiff,hx]
    · simp [mem_symmDiff,h]
  unfold d
  rw [r, card_insert_of_notMem]
  simp [mem_symmDiff,hx,hy]

lemma cross {M L t p q r s : ℚ} (tm : 0 < t) (mm : 0 ≤ M)
    (h1 : L*p*r ≤ M) (h2 : L*q*s ≤ M)
    (g1 : L*p*s ≤ t*M) (g2 : L*q*r ≤ t*M)
    (h0 : 0 ≤ L*p*r) :
    L*(p+q)*(r+s) ≤ (2+t+t⁻¹)*M := by
  have a := mul_le_mul h2 h1 h0 mm
  have b := mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr g2)
  by_cases c : M = 0
  · subst M; linarith
  have mt : 0 < t*M := mul_pos tm (lt_of_le_of_ne mm (Ne.symm c))
  have f : t * M * (t⁻¹*M) = M*M := by field_simp
  have cs : t*M*(L*p*s + L*q*r) ≤ t*M*((t+t⁻¹)*M) := by
    linarith only [a,b,f]
  have tcs := (mul_le_mul_iff_right₀ mt).mp cs
  linarith only [tcs,h1,h2]

theorem separation (U : V) (t : ℚ) (tm : 1 ≤ t) (A B : Family)
    (sa : A ⊆ U.powerset) (sb : B ⊆ U.powerset)
    (L : ℚ) (lm : 0 ≤ L) (sep : ∀ x ∈ A, ∀ y ∈ B, L ≤ t ^ d x y) :
    L*A.card*B.card ≤ (2+t+t⁻¹)^U.card := by
  have tp : 0 < t := by linarith
  induction U using Finset.induction_on generalizing A B L with
  | empty =>
    by_cases ea : A = ∅
    · simp [ea]
    by_cases eb : B = ∅
    · simp [eb]
    have u : A = {∅} := by
      simp only [powerset_empty] at sa
      exact (subset_singleton_iff.mp sa).resolve_left ea
    have v : B = {∅} := by
      simp only [powerset_empty] at sb
      exact (subset_singleton_iff.mp sb).resolve_left eb
    subst A; subst B
    simpa [d] using sep ∅ (by simp) ∅ (by simp)
  | @insert a U ha ih =>
    have out {x : V} (hx : x ∈ U.powerset) : a ∉ x :=
      fun h => ha (mem_powerset.mp hx h)
    have h1 := ih (low U A) (low U B) (filter_subset ..) (filter_subset ..)
      L lm fun _ h _ g => sep _ (mem_filter.mp h).2 _ (mem_filter.mp g).2
    have h2 := ih (high U a A) (high U a B) (filter_subset ..) (filter_subset ..)
      L lm (by
        intro x hx y hy
        obtain ⟨p,q⟩ := mem_filter.mp hx
        obtain ⟨r,s⟩ := mem_filter.mp hy
        simpa only [eqbit (out p) (out r)] using sep _ q _ s)
    have h3 := ih (low U A) (high U a B) (filter_subset ..) (filter_subset ..)
      (L/t) (div_nonneg lm tp.le) (by
        intro x hx y hy
        obtain ⟨p,q⟩ := mem_filter.mp hx
        obtain ⟨r,s⟩ := mem_filter.mp hy
        apply (div_le_iff₀ tp).mpr
        simpa only [diffbit (out p) (out r),pow_succ] using sep _ q _ s)
    have h4 := ih (high U a A) (low U B) (filter_subset ..) (filter_subset ..)
      (L/t) (div_nonneg lm tp.le) (by
        intro x hx y hy
        obtain ⟨p,q⟩ := mem_filter.mp hx
        obtain ⟨r,s⟩ := mem_filter.mp hy
        apply (div_le_iff₀ tp).mpr
        have c : d (insert a x) y = d x y + 1 := by
          have u := diffbit (out r) (out p)
          unfold d at *
          rw [symmDiff_comm (insert a x),symmDiff_comm x y]
          exact u
        simpa only [c,pow_succ] using sep _ q _ s)
    rw [split ha sa,split ha sb,Nat.cast_add,Nat.cast_add,card_insert_of_notMem ha,pow_succ']
    apply cross tp (by positivity) h1 h2 _ _ (by positivity)
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ tp] at h3
      simpa only [mul_comm t] using h3
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ tp] at h4
      simpa only [mul_comm t] using h4
end Screening.Cube
