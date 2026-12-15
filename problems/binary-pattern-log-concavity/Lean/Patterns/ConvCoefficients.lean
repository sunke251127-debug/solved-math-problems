import Patterns.ConvExtend
import Patterns.ConvBound

/-! A coefficientwise inequality with a lower bound on the output defect. -/

noncomputable section
namespace Patterns.Conv
open Finset

variable {a b A B : ℕ → ℝ} {s t c : ℝ}

theorem Profile.table_weight (p : Profile s c A) (a : ℕ → ℝ) :
    weight A (table a A) = paired a := by
  funext i k
  have hi := p.pos i
  have hk := p.pos k
  rw [weight, paired, paired, table, ratio, ratio]
  field_simp

theorem slack_add (s t c : ℝ) (P Q : ℕ → ℕ → ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    slack s t c P Q (fun i => f i + g i) n = slack s t c P Q f n + slack s t c P Q g n := by
  simp only [slack, bracket, mul_add, sum_add_distrib]
  ring

namespace Bound

variable (p : Bound s c a) (q : Bound t c b)
include p q

/-- The inequality for every nonnegative test of the total exponent. -/
theorem test (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ slack s t c (paired a) (paired b) f n := by
  have A := reference_profile p.shift p.gap p.one
  have B := reference_profile q.shift q.gap q.one
  have e := A.positive_test B (p.balanced A) (q.balanced B) f hf n
  rwa [A.table_weight, B.table_weight] at e

theorem center (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i j : ℕ) :
    (((i+j:ℕ):ℝ)+s+t+1-c) * defect s c a i * defect t c b j * f (2*i) ≤
      slack s t c (paired a) (paired b) f (i+j) := by
  have A := reference_profile p.shift p.gap p.one
  have B := reference_profile q.shift q.gap q.one
  have e := A.center_gain B (p.balanced A) (q.balanced B) f hf i j
  rwa [A.table_weight, B.table_weight, ← A.defect_eq, ← B.defect_eq] at e

theorem odd_strict (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : 0 < c) (hc1 : c < 1)
    {i j : ℕ} (hi : 0 < a i) (hi' : 0 < a (i+1)) (hj : 0 < b j) (hj' : 0 < b (j+1))
    (hF : 0 < f (2*i+1)) : 0 < slack s t c (paired a) (paired b) f (i+j+1) := by
  have A := reference_profile p.shift p.gap p.one
  have B := reference_profile q.shift q.gap q.one
  have h1 : 0 < table a (reference s c) i (i+1) :=
    mul_pos (div_pos hi (A.pos _)) (div_pos hi' (A.pos _))
  have h2 : 0 < table b (reference t c) j (j+1) :=
    mul_pos (div_pos hj (B.pos _)) (div_pos hj' (B.pos _))
  have e := A.odd_gain B (p.balanced A) (q.balanced B) f hf hc hc1 h1 h2 hF
  rwa [A.table_weight, B.table_weight] at e

private theorem defect_prefix (n l : ℕ) (hl : l ≤ n+1)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range l, ((n:ℝ)+s+t+1-c) * defect s c a i * defect t c b (n-i) * f (2*i)) ≤
      slack s t c (paired a) (paired b) f n := by
  induction l generalizing f with
  | zero => simpa using p.test q f hf n
  | succ l ih =>
    let g (d : ℕ) := if d = 2*l then 0 else f d
    let w (d : ℕ) := if d = 2*l then f d else 0
    have hg (d : ℕ) : 0 ≤ g d := by unfold g; split <;> first | exact le_rfl | exact hf _
    have hw (d : ℕ) : 0 ≤ w d := by unfold w; split <;> first | exact le_rfl | exact hf _
    have he : slack s t c (paired a) (paired b) f n =
        slack s t c (paired a) (paired b) g n + slack s t c (paired a) (paired b) w n := by
      rw [← slack_add]
      have e : (fun i => g i + w i) = f := by
        funext i
        unfold g w
        split <;> simp
      rw [e]
    rw [he, sum_range_succ]
    apply add_le_add
    · apply le_of_eq_of_le _ (ih (by omega) g hg)
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        rw [show g (2*i) = f (2*i) from if_neg (by omega)]
    · have e := p.center q w hw l (n-l)
      rwa [show l+(n-l) = n by omega, show w (2*l) = f (2*l) from if_pos rfl] at e

/-- Every even degree contributes the product of the two individual defects.
Testing with the indicator of a single degree gives the coefficientwise form. -/
theorem defect_test (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ((n:ℝ)+s+t+1-c) *
      (∑ i ∈ range (n+1), defect s c a i * defect t c b (n-i) * f (2*i)) ≤
      slack s t c (paired a) (paired b) f n := by
  rw [mul_sum]
  simp only [← mul_assoc]
  exact p.defect_prefix q n (n+1) le_rfl f hf

end Bound
end Patterns.Conv
