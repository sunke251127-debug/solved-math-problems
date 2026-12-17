import Patterns.DimerSymmetry

/-! A single bounded interval and the product of two intervals
compared with a shifted domino by likelihood-ratio order. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Y : Coeffs}

theorem bounded_sum (p : ℕ) (g : Coeffs) (h : g 0=0) (t : ℕ) :
    (capped p ⊛ g) t = ∑ i ∈ range p, g (t-1-i) := by
  obtain _|n := t
  · simp [convolve,capped,h]
  rw [Nat.add_sub_cancel]
  unfold convolve
  rw [sum_range_succ']
  simp only [capped,Nat.succ_sub_succ_eq_sub,show ¬1 ≤ 0 by omega,false_and,
    if_false,zero_mul,add_zero,ite_mul,one_mul]
  have he (i : ℕ) : (1 ≤ i+1 ∧ i+1 ≤ p) ↔ i < p := by omega
  simp only [he,← sum_filter]
  have hh : (range (n+1)).filter (fun i => i < p) ⊆ range p :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  apply sum_subset hh
  intro i hi hh'
  have := mem_range.mp hi
  simp only [mem_filter,mem_range] at hh'
  rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ i)]


theorem double_free (Y : Coeffs) (n : ℕ) :
    (unitPart ⊛ unitPart ⊛ Y) n=potential Y (n-1) := by
  cases n with
  | zero => simp [potential_zero,convolve,unitPart]
  | succ n => rw [Nat.add_sub_cancel,potential]

theorem domino_delay (p : ℕ) (Y : Coeffs) :
    delay (domino p ⊛ Y) 1=delay (potential Y) (p+2) := by
  rw [domino,delay_product _ _ _ (unit_kernel.product unit_kernel).zero,Length.assoc]
  funext n
  simp only [delay,double_free,show n-1-p-1=n-(p+2) by omega]

theorem double_sum (p : ℕ) (Y : Coeffs) (n : ℕ) :
    (step p ⊛ step p ⊛ Y) n =
      ∑ i ∈ range p, ∑ j ∈ range p, potential Y (n-(i+j+3)) := by
  rw [step,Length.assoc,Length.assoc,Length.swap unitPart (capped p)]
  have hz : (unitPart ⊛ unitPart ⊛ Y) 0=0 := by simp [convolve,unitPart]
  rw [bounded_sum p _ (by simp [convolve,capped])]
  refine sum_congr rfl fun i _ => ?_
  rw [bounded_sum p _ hz]
  refine sum_congr rfl fun j _ => ?_
  rw [double_free,show n-1-i-1-j-1=n-(i+j+3) by omega]

theorem reflected_sum (p : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range p, ∑ j ∈ range p, (f i j+f (p-1-i) (p-1-j))) =
      2*∑ i ∈ range p, ∑ j ∈ range p, f i j := by
  simp only [sum_add_distrib]
  have hr (i : ℕ) := sum_range_reflect (f i) p
  simp only [hr]
  rw [sum_range_reflect (fun i => ∑ j ∈ range p, f i j) p,two_mul]

theorem double_precedes (p : ℕ) (hp : Precedes Y (unitPart ⊛ Y)) (hy : ∀ i, 0 ≤ Y i) :
    Precedes (step p ⊛ step p ⊛ Y) (delay (domino p ⊛ Y) 1) := by
  rw [domino_delay]
  intro i j hij
  let f (n a b : ℕ) := potential Y (n-(a+b+3))
  have hn : ∀ t, 0 ≤ potential Y t := fun t => (potential_zero Y) ▸
    potential_mono hy (Nat.zero_le t)
  have h (a b : ℕ) (ha : a ∈ range p) (hb : b ∈ range p) :
      (f j a b+f j (p-1-a) (p-1-b))*potential Y (i-(p+2)) ≤
      (f i a b+f i (p-1-a) (p-1-b))*potential Y (j-(p+2)) := by
    rw [mem_range] at ha hb
    exact mirror_at (potential_zero Y) hn (potential_mirror hp hy) hij (by omega)
  have ht := sum_le_sum (s:=range p) fun a ha =>
    sum_le_sum (s:=range p) fun b hb => h a b ha hb
  simp only [← sum_mul,reflected_sum] at ht
  rw [double_sum,double_sum]
  unfold f at ht
  unfold delay
  linarith only [ht]

theorem single_precedes (p : ℕ) (hp : Precedes Y (unitPart ⊛ Y)) (hy : ∀ i, 0 ≤ Y i) :
    Precedes (step p ⊛ unitPart ⊛ Y) (delay (domino p ⊛ Y) 1) := by
  have hh := unit_kernel.product (prefix_kernel hp hy)
  rw [domino,delay_product _ _ _ (unit_kernel.product unit_kernel).zero,Length.assoc,
    step,Length.assoc]
  intro i j hij
  rw [bounded_sum p _ hh.zero,bounded_sum p _ hh.zero]
  simp only [delay,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [mem_range] at ha
  rw [mul_comm, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
  exact hh.translate (by omega) hij

end Patterns.Weighted.Dimer
