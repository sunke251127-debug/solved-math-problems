import Patterns.StripConvex

/-! Average over any square of admissible monomer lengths.
Opposite pairs are symmetric about the same integer delay. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

theorem double_average (q : ℕ) (F : ℕ → ℕ → ℝ) (x : ℝ)
    (h : ∀ i < q, ∀ j < q, 2*x ≤ F i j + F (q-1-i) (q-1-j)) :
    (q:ℝ)^2*x ≤ ∑ i ∈ range q, ∑ j ∈ range q, F i j := by
  have ht : (∑ _ ∈ range q, ∑ _ ∈ range q, 2*x) ≤
      ∑ i ∈ range q, ∑ j ∈ range q, (F i j+F (q-1-i) (q-1-j)) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)
  rw [reflected_sum] at ht
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  linarith

variable (m : Model) (p s n : ℕ)

theorem partial_row (i a q : ℕ) (hq : q ≤ p) :
    (∑ b ∈ range q, row m p s n i (a+b+1)) ≤ row m p s n (i+1) a := by
  have hh : (∑ b ∈ range q, row m p s n i (a+b+1)) ≤ spread m p s n i a :=
    sum_le_sum_of_subset_of_nonneg (range_mono hq) (fun _ _ _ => nn _ _ _ _ _ _)
  refine hh.trans ?_
  cases i with
  | zero =>
    rw [start]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (nn _ _ _ _ _ _))
  | succ i =>
    rw [advance]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (nn _ _ _ _ _ _))

theorem square (hs : 1 ≤ s) (i a q : ℕ) (hq : q ≤ p) :
    (q:ℝ)^2*row m p s n i (a+q+1) ≤ row m p s n (i+2) a := by
  apply le_trans _ (partial_row m p s n (i+1) a q hq)
  apply le_trans _ (sum_le_sum fun b _ => partial_row m p s n i (a+b+1) q hq)
  exact double_average q (fun b c => row m p s n i (a+b+1+c+1)) _
    (fun b hb c hc => reflect m p s n hs i _ _ _ (by omega))

theorem backbone (hp : 3 ≤ p) (hs : 1 ≤ s) (i a t : ℕ) :
    ((p:ℝ)-1)^(2*t)*row m p s n i (a+p*t) ≤ row m p s n (i+2*t) a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc i,Nat.mul_succ]
    apply le_trans _ (square m p s n hs (i+2*t) a (p-1) (by omega))
    rw [Nat.cast_sub (by omega),Nat.cast_one,show a+(p-1)+1=a+p by omega,
      show a+(p*t+p)=a+p+p*t by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_left (ih (a+p)) (sq_nonneg ((p:ℝ)-1))]

end Patterns.Weighted.Strip
