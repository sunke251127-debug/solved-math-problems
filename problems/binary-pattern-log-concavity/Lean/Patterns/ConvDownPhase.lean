import Patterns.ConvBinet
import Mathlib.Analysis.SpecificLimits.Basic

/-! The sharp weight threshold for a binomial square of type II.
The two bases are p/(2h) and p/(2d), where p = d-h and z = d h. -/

noncomputable section
open Filter Topology
namespace Patterns.Conv.TwoDown.Roots
variable (r : Roots)

def u := (r.d-r.h)/(2*r.h)
def v := (r.d-r.h)/(2*r.d)

def level (j : ℕ) := (1+r.d)^2 * r.u^j + (1-r.h)^2 * r.v^j

theorem u_pos : 0 < r.u := div_pos (zero_lt_one.trans_le r.hp) (by linarith [r.hh])

theorem v_pos : 0 < r.v := div_pos (zero_lt_one.trans_le r.hp) (by linarith [r.hd])

theorem v_lt : r.v < 1 := by
  rw [v, div_lt_one (show 0 < 2*r.d by linarith [r.hd])]
  linarith [r.hd,r.hh]

/-- The change of sides is exactly 4z = 3p². -/
theorem critical : r.u < 1 ↔ 3*(r.d-r.h)^2 < 4*(r.d*r.h) := by
  rw [u, div_lt_one (show 0 < 2*r.h by linarith [r.hh])]
  have h : 0 < 3*r.d-r.h := by linarith [r.hp,r.hh]
  rw [← mul_lt_mul_iff_left₀ h]
  constructor <;> intro h' <;> linarith only [h']

theorem S_pos (j : ℕ) : 0 < r.S j := by
  have h₁ : 0 < 1 - r.h := sub_pos.mpr r.hl
  have h₂ : (1-r.h)^2 < (1+r.d)^2 := by nlinarith [r.hd,r.hh]
  have he := pow_le_pow_left₀ r.hh.le (show r.h ≤ r.d by linarith [r.hp]) j
  have ha := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₂ he (sq_nonneg (1-r.h))
    (pow_pos (zero_lt_one.trans r.hd) j)
  have hb : -r.h^j ≤ (-r.h)^j := by
    have := neg_abs_le ((-r.h)^j)
    simpa only [abs_pow, abs_neg, abs_of_pos r.hh] using this
  unfold S
  linarith only [ha, mul_le_mul_of_nonneg_left hb (sq_nonneg (1-r.h))]

theorem even_column (j : ℕ) :
    turan (squareMass r.coeff) (2*j+2) < 0 := by
  have h : 0 < (2:ℝ)^(2*j+1+1)*r.H/(r.d+r.h)^2 :=
    div_pos (mul_pos (by positivity) r.H_pos) (pow_pos r.denom 2)
  rw [turan_formula]
  apply mul_neg_of_pos_of_neg h
  have hn : -2*r.d*r.h < 0 := by
    have h₁ := r.hh
    have h₂ := r.hd
    nlinarith
  have hh := mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero hn.ne) j) hn
  rw [diffTerm, pow_succ, pow_mul]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (mul_pos (by norm_num) r.H_pos) hh).trans
    (mul_pos (pow_pos (zero_lt_one.trans_le r.hp) _) (r.S_pos _)))

theorem odd_column (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      turan (squareMass r.coeff) (2*j+1) = c * (2*r.H-r.level (2*j)) := by
  have hd : 0 < r.d := zero_lt_one.trans r.hd
  have hh := r.hh
  let b := 2*r.d*r.h
  have hb : 0 < b := by dsimp [b]; positivity
  have ax : b * r.u = (r.d-r.h)*r.d := by
    unfold b u
    field_simp
  have ay : b * r.v = (r.d-r.h)*r.h := by
    unfold b v
    field_simp
  have he : r.diffTerm (2*j) = b^(2*j)*(2*r.H - r.level (2*j)) := by
    unfold diffTerm level S
    rw [show -2*r.d*r.h = -b by dsimp [b]; ring,
      Even.neg_pow (even_two_mul j) b, Even.neg_pow (even_two_mul j) r.h]
    have hu := congrArg (fun x : ℝ => x^(2*j)) ax
    have hv := congrArg (fun x : ℝ => x^(2*j)) ay
    simp only [mul_pow] at hu hv
    rw [mul_sub, mul_add (b^(2*j)), mul_left_comm (b^(2*j)) ((1+r.d)^2),
      mul_left_comm (b^(2*j)) ((1-r.h)^2), hu, hv]
    ring
  rw [turan_formula, he, ← mul_assoc]
  exact ⟨_, mul_pos (div_pos (mul_pos (by positivity) r.H_pos) (pow_pos r.denom _))
    (pow_pos hb _), rfl⟩

theorem below_critical (h : 4*(r.d*r.h) ≤ 3*(r.d-r.h)^2) (j : ℕ) :
    turan (squareMass r.coeff) (2*j+1) < 0 := by
  have hu : 1 ≤ r.u := not_lt.mp (mt r.critical.mp h.not_gt)
  have hs : 2*r.H < (1+r.d)^2 := by
    unfold H
    have h₁ : 0 < 1+r.d := by linarith [r.hd]
    rw [← mul_assoc, sq (1+r.d)]
    nlinarith [r.hh,r.hd]
  have h₂ := le_mul_of_one_le_right (sq_nonneg (1+r.d)) (one_le_pow₀ hu (n := 2*j))
  obtain ⟨c,hc,he⟩ := r.odd_column j
  rw [he]
  apply mul_neg_of_pos_of_neg hc
  apply sub_neg.mpr
  exact hs.trans_le (h₂.trans (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (pow_nonneg r.v_pos.le _))))

theorem decrease (h : 3*(r.d-r.h)^2 < 4*(r.d*r.h)) : StrictAnti r.level := by
  intro i j hij
  exact add_lt_add
    (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ r.u_pos (r.critical.mpr h) hij)
      (pow_pos (by linarith [r.hd]) 2))
    (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ r.v_pos r.v_lt hij)
      (pow_pos (sub_pos.mpr r.hl) 2))

theorem persists {i j : ℕ} (hij : i < j) (hi : 0 ≤ turan (squareMass r.coeff) (2*i+1)) :
    0 < turan (squareMass r.coeff) (2*j+1) := by
  have h : 3*(r.d-r.h)^2 < 4*(r.d*r.h) := lt_of_not_ge fun hn =>
    (r.below_critical hn i).not_ge hi
  obtain ⟨c,hc,he⟩ := r.odd_column i
  obtain ⟨e,he',hf⟩ := r.odd_column j
  rw [he] at hi
  rw [hf]
  exact mul_pos he' (sub_pos.mpr ((r.decrease h (show 2*i < 2*j by omega)).trans_le
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hi hc))))

theorem above_critical (h : 3*(r.d-r.h)^2 < 4*(r.d*r.h)) :
    ∀ᶠ j : ℕ in atTop, 0 < turan (squareMass r.coeff) (2*j+1) := by
  have hl : Tendsto r.level atTop (𝓝 0) := by
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one r.u_pos.le (r.critical.mpr h)
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one r.v_pos.le r.v_lt
    simpa only [mul_zero, add_zero, level] using
      (a.const_mul ((1+r.d)^2)).add (b.const_mul ((1-r.h)^2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const
    (mul_pos (by norm_num : (0:ℝ) < 2) r.H_pos))
  filter_upwards [eventually_ge_atTop N] with j hj
  obtain ⟨c,hc,he⟩ := r.odd_column j
  rw [he]
  exact mul_pos hc (sub_pos.mpr (hN (2*j) (by omega)))

end Patterns.Conv.TwoDown.Roots
