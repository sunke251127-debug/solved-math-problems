import Patterns.ContactDegree

/-!
# An obstruction to identical rational functions

The odd-score formula for index j differs from its constant term
by a nonzero multiple of z^j divided by a polynomial with constant
term one. No quotient with both degrees smaller than j can equal it
identically. The denominator of the competing quotient may vanish
at zero.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Axis

def Law.wedge (f g : Law) := f.num*g.den - g.num*f.den

theorem Law.wedge_iff {f g : Law} {z : ℝ} (hf : 0 < aeval z f.den) (hg : 0 < aeval z g.den) :
    aeval z (f.wedge g) = 0 ↔ f.value z = g.value z := by
  rw [wedge,map_sub,map_mul,map_mul,sub_eq_zero,value,value,div_eq_div_iff hf.ne' hg.ne']

theorem tiling_base (P j : ℕ) : (tiling P j).coeff 0 = 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [tiling]
    | j+2 => simp [tiling,ratioX,mul_coeff_zero,ih (j+1) (by omega)]

theorem tiling_coprime (P j : ℕ) : IsCoprime (X : ℚ[X]) (tiling P j) := by
  have h : X ∣ tiling P j - 1 := X_dvd_iff.mpr (by simp [tiling_base])
  obtain ⟨q,hq⟩ := h
  exact ⟨-q,1,by linear_combination hq⟩

theorem flat_degree (j : ℕ) :
    (flatLaw j).num.natDegree ≤ 0 ∧ (flatLaw j).den.natDegree ≤ 0 := by
  have h : ((j:ℚ[X])+1).natDegree ≤ 0 := natDegree_add_le_of_degree_le (by simp) (by simp)
  exact ⟨h,natDegree_add_le_of_degree_le h (by simp)⟩

theorem Law.odd_distinct {P j : ℕ} (hp : 1 ≤ P) (f : Law)
    (hn : f.den ≠ 0) (ha : f.num.natDegree < j) (hb : f.den.natDegree < j) :
    f.wedge (oddLaw P j) ≠ 0 := by
  intro h
  have he : f.wedge (flatLaw j) * tiling P j^2 =
      -(((j:ℚ[X])+1)^2 * f.den * ratioX P^j) := by
    simp only [wedge,oddLaw,flatLaw] at h ⊢
    linear_combination h
  have hc : ((j:ℚ[X])+1) ≠ 0 := by
    intro hz
    have h0 := congrArg (aeval (0:ℝ)) hz
    simp only [map_add,map_natCast,map_one,map_zero] at h0
    linarith
  have hp' : (P:ℚ) ≠ 0 := by positivity
  have hx : ratioX P ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by positivity)) X_ne_zero
  have hw : f.wedge (flatLaw j) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) hn)
      (pow_ne_zero _ hx))) he.symm
  have hdiv : X^j ∣ f.wedge (flatLaw j) := by
    refine ((tiling_coprime P j).pow (m:=j) (n:=2)).dvd_of_dvd_mul_right ?_
    rw [he,ratioX,mul_pow]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hd := natDegree_le_of_dvd hdiv hw
  rw [natDegree_X_pow] at hd
  have hl : (f.wedge (flatLaw j)).natDegree < j := by
    unfold wedge
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    obtain ⟨hu,hv⟩ := flat_degree j
    exact max_lt (lt_of_le_of_lt natDegree_mul_le (by omega))
      (lt_of_le_of_lt natDegree_mul_le (by omega))
  exact hl.not_ge hd

end Patterns.Weighted.Joint
