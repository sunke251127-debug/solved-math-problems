import Patterns.AxisFlowStairLength
import Patterns.SpaceSum

/-!
# Monotonicity of an unnormalized first moment

Multiply each ordered pair by its index difference.
Summing the two orientations of a pair makes the
sign manifest. No mass needs to be positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Space

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem weighted_order (h : ∀ i j : ℕ, i ≤ j → f j*g i ≤ f i*g j) (t : ℕ) :
    (∑ i ∈ range t, (i:ℝ)*f i)*(∑ j ∈ range t, g j) ≤
      (∑ i ∈ range t, f i)*(∑ j ∈ range t, (j:ℝ)*g j) := by
  let D (i j : ℕ) := f i*((j:ℝ)*g j) - (i:ℝ)*f i*g j
  have he (i j : ℕ) (hij : i ≤ j) : 0 ≤ D i j+D j i := by
    have ht : (i:ℝ) ≤ j := by exact_mod_cast hij
    dsimp only [D]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (h i j hij))]
  have hh : 0 ≤ ∑ i ∈ range t, ∑ j ∈ range t, (D i j+D j i) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    rcases le_total i j with h'|h'
    · exact he i j h'
    rw [add_comm]
    exact he j i h'
  simp only [sum_add_distrib] at hh
  have ha : 0 ≤ ∑ i ∈ range t, ∑ j ∈ range t, D i j := by
    rw [sum_comm (f:=fun i j => D j i)] at hh
    linarith only [hh]
  simp only [D,sum_sub_distrib,← mul_sum,← sum_mul] at ha
  exact sub_nonneg.mp ha

theorem term_weighted_order (hp : 24 ≤ p) (hb : b ≤ 1) (hs : 2 ≤ s)
    (hn : n+1 ≤ (s-1)*p) (r t : ℕ) (hz : 0 ≤ z) :
    (∑ i ∈ range (t+1), (i:ℝ)*(z^i*term p b s n r i b))*series p b s (n+1) r b t z ≤
      series p b s n r b t z*(∑ i ∈ range (t+1), (i:ℝ)*(z^i*term p b s (n+1) r i b)) := by
  apply weighted_order (f:=fun i => z^i*term p b s n r i b)
    (g:=fun i => z^i*term p b s (n+1) r i b)
  intro i j hij
  linarith only [mul_le_mul_of_nonneg_left (term_length hp hb hs hn r hij)
    (mul_nonneg (pow_nonneg hz i) (pow_nonneg hz j))]

end Patterns.Weighted.AxisFlow
