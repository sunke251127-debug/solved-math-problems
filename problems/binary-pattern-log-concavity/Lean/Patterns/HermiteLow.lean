import Patterns.HermiteProduct

/-! Formulas for a fixed number of coefficients, uniformly in the index. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def unitMass (m : ℕ) : ℝ := 1 / (m.factorial : ℝ)

theorem unit_pos (m : ℕ) : 0 < unitMass m := by
  unfold unitMass
  exact div_pos one_pos (by exact_mod_cast Nat.factorial_pos m)

def falling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => (x-d)*falling x d

theorem lower_mass (n d : ℕ) (h : d ≤ n) :
    unitMass (n-d) = falling n d * unitMass n := by
  induction d with
  | zero => simp [falling]
  | succ d ih =>
    rw [falling,mul_assoc,← ih (by omega)]
    generalize he : n-(d+1) = m
    rw [show n-d=m+1 by omega, show (n:ℝ) - d = (m:ℝ) + 1 by
          rw [← Nat.cast_sub (by omega : d ≤ n), show n-d=m+1 by omega]
          push_cast
          rfl]
    unfold unitMass
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem low_coeff (r t j q : ℕ) (hj : j ≤ t) (hq : (t-j)/2 ≤ q) :
    (E (2*r+t)).coeff j =
      if (t-j)%2=0 then
        falling ((r:ℝ)+q) (q-(t-j)/2)*unitMass (r+q)/(j.factorial : ℝ) else 0 := by
  rw [coeff_E,if_pos (by omega)]
  have h₀ := lower_mass (r+q) (q-(t-j)/2) (by omega)
  rw [Nat.cast_add] at h₀
  rw [← h₀,show r+q-(q-(t-j)/2)=r+(t-j)/2 by omega]
  split
  next ho =>
    rw [show 2*r+t-j = 2*(r+(t-j)/2) by omega,half_even]
    rfl
  next ho =>
    rw [show 2*r+t-j = 2*(r+(t-j)/2)+1 by omega, half_odd,zero_div]

theorem product_coeff (p q : ℝ[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ Finset.range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => p.coeff a * q.coeff b) j

end Patterns.Hermite
