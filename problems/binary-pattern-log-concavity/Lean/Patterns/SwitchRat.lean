import Patterns.SwitchRoots
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! A rational switch would have numerator one in lowest terms.
None of the four isolating intervals contains such a number. -/

noncomputable section
namespace Patterns.Weighted.Switch

private def integral (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => b
  | k+2 => b*integral a b (k+1) + a*(b*integral a b k)

private theorem integral_coprime {a b : ℕ} (h : Nat.Coprime a b) (k : ℕ) :
    Nat.Coprime a (integral a b k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [integral]
    | 1 => exact h
    | j+2 =>
      rw [integral,Nat.coprime_add_mul_left_right]
      exact h.mul_right (ih _ (by omega))

private theorem integral_scale {a b : ℕ} (hb : 0 < b) (k : ℕ) :
    (integral a b k:ℝ) = (b:ℝ)^k * pol (a/b) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [integral,pol]
    | j+2 =>
      rw [integral,pol]
      push_cast
      rw [ih (j+1) (by omega),ih j (by omega),pow_succ (b:ℝ) (j+1)]
      field_simp
      ring

private theorem integral_loss {a b : ℕ} (hb : 0 < b) (k : ℕ) :
    loss k (a/b) * (integral a b k:ℝ)^2 = (a:ℝ)^k*b^k := by
  have hp := (pol_pos (by positivity : 0 ≤ (a:ℝ)/b) k).ne'
  rw [loss,integral_scale hb,div_pow]
  field_simp

private theorem root_reduced {a b k : ℕ} (hab : Nat.Coprime a b)
    (hb : 0 < b) (hk : 1 ≤ k) (h : compareAt k (a/b) = 1) : a = 1 := by
  let u := integral a b k
  let v := integral a b (k+1)
  have hr : (u:ℝ)^2*v^2 =
      ((k:ℝ)+3)*(k+1)^2*((a:ℝ)^k*b^k)*v^2 +
      ((k:ℝ)+2)^3*((a:ℝ)^(k+1)*b^(k+1))*u^2 := by
    rw [← integral_loss hb,← integral_loss hb]
    dsimp only [u,v]
    unfold compareAt at h
    linear_combination -((integral a b k:ℝ)^2 * (integral a b (k+1):ℝ)^2)*h
  have hi : u^2*v^2 = (k+3)*(k+1)^2*(a^k*b^k)*v^2 +
      (k+2)^3*(a^(k+1)*b^(k+1))*u^2 := by exact_mod_cast hr
  apply ((Nat.Coprime.pow_right 2 (integral_coprime hab k)).mul_right
    (Nat.Coprime.pow_right 2 (integral_coprime hab (k+1)))).eq_one_of_dvd
  change a ∣ u^2 * v^2
  rw [hi]
  have hd (i : ℕ) (hi : 1 ≤ i) : a ∣ a^i*b^i :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd k hk) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd (k+1) (by omega)) _) _)

private theorem bracket_not_unit {k b : ℕ} (hb : 0 < b) (h : bracket k (1/b)) :
    False := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have cut (i : ℕ) (h₁ : 1/(i+1:ℝ) < 1/b) (h₂ : (1:ℝ)/b < 1/(i:ℝ)) (hi : 0 < i) :
      False := by
    rw [div_lt_div_iff₀ (by positivity) hb'] at h₁
    rw [div_lt_div_iff₀ hb' (by positivity)] at h₂
    have hl : i < b := by exact_mod_cast (show (i:ℝ) < b by linarith)
    have hu : b < i+1 := by exact_mod_cast (show (b:ℝ) < i+1 by linarith)
    omega
  rcases h with ⟨_,hl,hu⟩|⟨_,hl,hu⟩|⟨_,hl,hu⟩|⟨_,hl,hu⟩
  · exact cut 6 (lt_trans (by norm_num) hl) (lt_trans hu (by norm_num)) (by decide)
  · exact cut 2 (lt_trans (by norm_num) hl) (lt_trans hu (by norm_num)) (by decide)
  · exact cut 1 (lt_trans (by norm_num) hl) (lt_trans hu (by norm_num)) (by decide)
  · exact cut 1 (lt_trans (by norm_num) hl) (lt_trans hu (by norm_num)) (by decide)

theorem Root.irrational {k : ℕ} (hk : 1 ≤ k) (he : k%2=0)
    {t : ℝ} (ht : Root k t) (hu : t ≤ 1) : Irrational t := by
  have hbr := root_location hk he ht hu
  rintro ⟨q,rfl⟩
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast ht.1.le)
  have hq : (q:ℝ) = (q.num.natAbs:ℝ)/q.den := by
    rw [Rat.cast_def,Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast hn)]
  have hm := ht.2
  rw [hq] at hm hbr
  have hd := root_reduced q.reduced q.den_pos hk hm
  rw [hd,Nat.cast_one] at hbr
  exact bracket_not_unit q.den_pos hbr

/-- A positive root of c * loss k t = 1, for integer c and k > 0,
has numerator one whenever it is rational. -/
theorem rational_loss_le_one {k c : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (h : (c:ℝ) * loss k t = 1) (hr : ¬ Irrational t) : t ≤ 1 := by
  obtain ⟨q,rfl⟩ := not_not.mp hr
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast ht.le)
  have hq : (q:ℝ) = (q.num.natAbs:ℝ)/q.den := by
    rw [Rat.cast_def,Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast hn)]
  rw [hq] at h ⊢
  let a := q.num.natAbs
  let b := q.den
  have he : (c:ℝ)*((a:ℝ)^k*b^k) = (integral a b k:ℝ)^2 := by
    rw [← integral_loss q.den_pos,← mul_assoc,h,one_mul]
  have hi : c*(a^k*b^k) = (integral a b k)^2 := by exact_mod_cast he
  have ha : a = 1 := by
    apply (Nat.Coprime.pow_right 2 (integral_coprime q.reduced k)).eq_one_of_dvd
    change a ∣ (integral a b k)^2
    rw [← hi]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  change (a:ℝ)/b ≤ 1
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast q.den_pos
  rw [ha,Nat.cast_one,div_le_iff₀ (by positivity),one_mul]
  exact hb

end Patterns.Weighted.Switch
