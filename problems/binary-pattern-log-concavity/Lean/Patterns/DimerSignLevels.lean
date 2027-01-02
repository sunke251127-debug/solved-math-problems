import Mathlib.Data.Int.Interval
import Patterns.WeightedRows

/-!
# Finite sums at integer levels

The support of a coefficient is finite. Splitting a natural
multiplicity into unit layers makes telescoping available on
each of its nonempty superlevel intervals.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {u v c : ℤ} {S : Finset ℤ} {U : ℤ → ℕ}

theorem interval_sum (f : ℤ → ℝ) (h : u ≤ v) :
    (∑ i ∈ Icc u v, (f i - f (i+1))) = f u - f (v+1) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, v=u+n := ⟨(v-u).toNat,by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Icc u (u+(n.succ:ℤ)) = insert (u+n+1) (Icc u (u+(n:ℤ))) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by rw [mem_Icc]; omega),ih,
      show u+(n.succ:ℤ)=u+n+1 by omega]
    ring

def level (S : Finset ℤ) (U : ℤ → ℕ) (b : ℕ) :=
  S.filter fun i => b < U i

theorem layers (S : Finset ℤ) (U : ℤ → ℕ) (f : ℤ → ℝ) (N : ℕ)
    (h : ∀ i ∈ S, U i ≤ N) :
    (∑ i ∈ S, (U i:ℝ)*f i) = ∑ b ∈ range N, ∑ i ∈ level S U b, f i := by
  unfold level
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have he : (range N).filter (fun b => b < U i) = range (U i) := by
    have := h i hi
    ext b
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

def Peaks (U : ℤ → ℕ) : Prop :=
  ∀ i j k : ℤ, i ≤ j → j ≤ k → min (U i) (U k) ≤ U j

def RightOf (U : ℤ → ℕ) (c : ℤ) : Prop :=
  ∀ i : ℤ, i+i ≤ c → U i ≤ U (c-i)

def Covers (S : Finset ℤ) (U : ℤ → ℕ) : Prop :=
  ∀ i, 0 < U i → i ∈ S

theorem interval_of_peaks (hc : Covers S U) (hp : Peaks U)
    (hr : RightOf U c) {b : ℕ} (hb : (level S U b).Nonempty) :
    ∃ u v, u ≤ v ∧ c ≤ u+v ∧ level S U b = Icc u v := by
  let T := level S U b
  let l := T.min' hb
  let r := T.max' hb
  have hl : l ∈ T := min'_mem T hb
  have hu : r ∈ T := max'_mem T hb
  have h₁ : b < U l := (mem_filter.mp hl).2
  have h₂ : b < U r := (mem_filter.mp hu).2
  have hm (i) (hi : i ∈ T) : l ≤ i ∧ i ≤ r := ⟨min'_le T i hi,le_max' T i hi⟩
  have h₃ := (hm l hl).2
  refine ⟨l,r,h₃,?_,?_⟩
  · by_cases hh : l+l ≤ c
    · have hv := h₁.trans_le (hr l hh)
      have ht : c-l ∈ T := mem_filter.mpr ⟨hc _ (by omega),hv⟩
      have := (hm _ ht).2
      omega
    omega
  ext i
  rw [mem_Icc]
  refine ⟨hm i,fun hi => ?_⟩
  have h : b < U i := (lt_min h₁ h₂).trans_le (hp _ _ _ hi.1 hi.2)
  exact mem_filter.mpr ⟨hc _ (by omega),h⟩

end Patterns.Weighted.DimerSign
