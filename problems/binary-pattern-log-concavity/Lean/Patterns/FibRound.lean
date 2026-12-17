import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A quantitative rounding lemma for a Fibonacci switch.
The radius accounts for the irrational part even if the rational
part has exponentially many units. -/

namespace Patterns.FibRow

def rounded (p q d : ℕ) := (p-Nat.sqrt (5*q^2)-1)/d+1

private theorem bracket (q : ℕ) (hq : 0 < q) :
    let a := Nat.sqrt (5*q^2)
    (a:ℝ)+1/(2*a+2) ≤ (q:ℝ)*Real.sqrt 5 ∧
      (q:ℝ)*Real.sqrt 5 ≤ (a:ℝ)+1-1/(2*a+2) := by
  intro a
  let y := (q:ℝ)*Real.sqrt 5
  have hy : 0 ≤ y := by unfold y;positivity
  have he : y^2 = ((5*q^2:ℕ):ℝ) := by
    unfold y
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    push_cast;ring
  have hi : Irrational y := by
    have h : Irrational (Real.sqrt 5) := by
      simpa using (show Nat.Prime 5 by decide).irrational_sqrt
    exact h.natCast_mul (by omega)
  have h₀ : Real.sqrt ((5*q^2:ℕ):ℝ) = y := by rw [← he,Real.sqrt_sq hy]
  have hl : (a:ℝ) < y :=
    lt_of_le_of_ne (Real.nat_sqrt_le_real_sqrt.trans_eq h₀) (hi.ne_nat a).symm
  have hu : y < (a:ℝ)+1 := h₀.symm.trans_lt Real.real_sqrt_lt_nat_sqrt_succ
  have hp : a^2 < 5*q^2 := by
    have h := pow_lt_pow_left₀ hl (by positivity) (show 2 ≠ 0 by decide)
    rw [he] at h
    exact_mod_cast h
  have hp' : 5*q^2 < (a+1)^2 := by
    have h := pow_lt_pow_left₀ hu hy (show 2 ≠ 0 by decide)
    rw [he] at h
    exact_mod_cast h
  have ha : (a:ℝ)^2+1 ≤ y^2 := by rw [he];exact_mod_cast hp
  have hb : y^2+1 ≤ ((a:ℝ)+1)^2 := by rw [he];exact_mod_cast hp'
  change (a:ℝ)+1/(2*a+2) ≤ y ∧ y ≤ (a:ℝ)+1-1/(2*a+2)
  constructor
  · rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hl.le)
      (show 0 ≤ (a:ℝ)+2-y by linarith)]
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith only [hb,sq_nonneg ((a:ℝ)+1-y)]

/-- Every point inside the certified radius has exactly the same
strict comparisons with all positive integers. -/
theorem stable_round (p q d n : ℕ) (hq : 0 < q) (hd : 0 < d) (hn : 1 ≤ n) (x : ℝ)
    (hx : |x-((p:ℝ)-q*Real.sqrt 5)/d| <
      1/((d:ℝ)*(2*(Nat.sqrt (5*q^2):ℝ)+2))) :
    ((n:ℝ) < x ↔ n < rounded p q d) ∧ (x < (n:ℝ) ↔ rounded p q d ≤ n) := by
  let a := Nat.sqrt (5*q^2)
  obtain ⟨hl,hu⟩ := bracket q hq
  have he : rounded p q d ≤ n ↔ p ≤ n*d+a := by
    have hm : 0 < n*d := Nat.mul_pos hn hd
    unfold rounded a
    rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hd]
    omega
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have h := abs_lt.mp hx
  have hhi := mul_lt_mul_of_pos_right h.2 hpos
  have hlo := mul_lt_mul_of_pos_right h.1 hpos
  have ht : 1/((d:ℝ)*(2*(a:ℝ)+2))*d=1/(2*(a:ℝ)+2) := by field_simp
  rw [sub_mul,div_mul_cancel₀ _ hpos.ne',ht] at hhi
  rw [neg_mul,ht,sub_mul,div_mul_cancel₀ _ hpos.ne'] at hlo
  rcases le_or_gt (rounded p q d) n with hle|hgt
  · have hp : (p:ℝ) ≤ (n:ℝ)*d+a := by exact_mod_cast he.mp hle
    have hy : x < (n:ℝ) := lt_of_mul_lt_mul_right (by linarith only [hp,hhi,hl]) hpos.le
    exact ⟨iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hle),iff_of_true hy hle⟩
  · have hp : (n:ℝ)*d+a+1 ≤ p := by
      exact_mod_cast (show n*d+a+1 ≤ p by omega)
    have hy : (n:ℝ) < x := lt_of_mul_lt_mul_right (by linarith only [hp,hlo,hu]) hpos.le
    exact ⟨iff_of_true hy hgt,iff_of_false (not_lt.mpr hy.le) (not_le.mpr hgt)⟩

end Patterns.FibRow
