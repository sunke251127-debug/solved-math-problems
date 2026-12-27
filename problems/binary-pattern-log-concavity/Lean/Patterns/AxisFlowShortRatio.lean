import Patterns.AxisFlowShortPair

/-!
# Geometric majorant for the dimer terms

The density lower bound is preserved when two slots and
one full width are removed. Iterate the one-step estimate
only over indices which can have nonzero coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

def discount (p t : ℕ) (x : ℝ) := (1-x)^(p-t)

theorem dimer_step (ht : 2 ≤ t) (hp : t ≤ p) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : (↑(n-a) : ℝ)*x ≤ d) (hd : 2 ≤ d) :
    shifted n (d-2) (a+p) ≤ 1/(t.choose 2:ℝ) * discount p t x * shifted n d a := by
  have hw := (pair_shift hp hd n a).trans (short_shift hx hu h (p-t))
  have hp' : 0 < (t.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos ht
  rw [discount,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp']
  linarith only [hw]

theorem dimer_power (ht : 2 ≤ t) (hp : t ≤ p) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hl : 2 ≤ (p:ℝ)*x) (hn : (n:ℝ)*x ≤ d) (hi : 2*i ≤ d) :
    shifted n (d-2*i) (i*p) ≤ (1/(t.choose 2:ℝ) * discount p t x)^i * shifted n d 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht := dimer_step ht hp hx hu (short_invariant hl hn i) (by omega)
    rw [Nat.succ_mul i p,show d-2*(i+1)=d-2*i-2 by omega,pow_succ',mul_assoc (1/(t.choose 2:ℝ) * discount p t x)]
    exact ht.trans (mul_le_mul_of_nonneg_left (ih (by omega))
      (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu) _)))

end Patterns.Weighted.AxisFlow
