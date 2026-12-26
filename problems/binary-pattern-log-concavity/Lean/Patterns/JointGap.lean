import Patterns.JointWords
import Patterns.ResAlternation

/-!
# Rational extension of a scaled gap

For every orientation the extension is regular at (z, 0) when z ≥ 0.
Its denominator is a positive square there. The leading term is
identified by uniqueness of the fixed-column limit.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Axis Filter Topology Eventual

variable (c : Center) {z u : ℝ}

def normalized (k : ℕ) : Form :=
  C (C (1 / (((k+degreeShift c).factorial : ℕ) : ℚ))) * countForm c k

def quotient : Fraction :=
  ⟨((c.k:Form)+1) * (normalized c c.k^2 - normalized c (c.k-1)*normalized c (c.k+1)),
    normalized c c.k^2⟩

theorem normalized_eval (z u : ℝ) (k : ℕ) :
    atPair z u (normalized c k) =
      atPair z u (countForm c k) / ((k+degreeShift c).factorial:ℝ) := by
  rw [normalized,map_mul,pair_C,aeval_C]
  rw [map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv, mul_comm]

theorem quotient_nonzero (h : 0 < atPair z u (countForm c c.k)) :
    atPair z u (quotient c).bot ≠ 0 := by
  change atPair z u (normalized c c.k^2) ≠ 0
  rw [map_pow,normalized_eval]
  positivity

theorem quotient_origin (hz : 0 ≤ z) : atPair z 0 (quotient c).bot ≠ 0 :=
  quotient_nonzero c (count_pos c hz _)

private theorem normalized_at (hz : 0 ≤ z) (n k : ℕ) (hn : lengthBound c ≤ n)
    (hk : k ≤ c.k + 1) :
    atPair z (1/n) (normalized c k) = counts c z n k / (n:ℝ)^(k+degreeShift c) := by
  rw [normalized_eval, count_eval c hz _ _ hk hn, unitScale]
  have h : (((k+degreeShift c).factorial : ℕ):ℝ) ≠ 0 := by positivity
  field_simp

private theorem cancel (a b e x : ℝ) (hx : 0 < x) (hb : 0 < b) (s k : ℕ) :
    ((k:ℝ)+1)*((b/x^(s+1))^2 - a/x^s*(e/x^(s+2))) / (b/x^(s+1))^2 =
      ((k:ℝ)+1)*(1-a*e/b^2) := by
  rw [pow_succ x (s+1),pow_succ x s]
  field_simp

theorem quotient_eval (hz : 0 ≤ z) (n : ℕ) (hn : lengthBound c ≤ n)
    (hi : 0 < counts c z n c.k) :
    (quotient c).val z (1/n) = trial c z n := by
  have hk := c.hk
  have hp : 0 < (n:ℝ) := by unfold lengthBound at hn; exact_mod_cast (show 0 < n by omega)
  simp only [Fraction.val,quotient,map_mul,map_sub,map_pow,map_add,map_natCast,map_one,
    normalized_at c hz n c.k hn (by omega), normalized_at c hz n (c.k+1) hn le_rfl,
    normalized_at c hz n (c.k-1) hn (by omega), trial]
  rw [show c.k+degreeShift c=c.k-1+degreeShift c+1 by omega,
    show c.k+1+degreeShift c=c.k-1+degreeShift c+2 by omega]
  exact cancel _ _ _ _ hp hi _ _

theorem approach (z : ℝ) :
    Tendsto (fun n : ℕ => (z,1/(n:ℝ))) atTop (𝓝 (z,0)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_one_div_atTop_nhds_zero_nat

theorem quotient_limit (hz : 0 ≤ z) :
    let w := c.atWeight z hz
    (quotient c).val z 0 = column w.model (w.correction false) c.k := by
  have h := ((quotient c).continuousAt (quotient_origin c hz)).tendsto.comp (approach z)
  apply tendsto_nhds_unique _ (trial_limit c hz)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (lengthBound c),
      (c.atWeight z hz).supported_eventually c.k] with n hn hi
  exact quotient_eval c hz n hn hi

end Patterns.Weighted.Joint
