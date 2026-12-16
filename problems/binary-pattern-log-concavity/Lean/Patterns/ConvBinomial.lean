import Patterns.ConvPower
import Mathlib.Data.Nat.Choose.Basic

/-! Literal normalization by a binomial coefficient raised to a real
power. The inequalities here use the original row, not its reversal. -/

noncomputable section
namespace Patterns.Conv

/-- The normalized row is tested where all three binomial denominators
are positive, including columns where some counts vanish. -/
structure BinomialBound (α : ℝ) (m : ℕ) (a : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  cap : ∀ i, 0 < a i → i ≤ m
  step : ∀ i, i+2 ≤ m →
    (a i / (m.choose i : ℝ)^α) * (a (i+2) / (m.choose (i+2) : ℝ)^α) ≤
      (a (i+1) / (m.choose (i+1) : ℝ)^α)^2

variable {m n i : ℕ} {α : ℝ} {a b : ℕ → ℝ}

private theorem choose_succ_cast {j : ℕ} (hj : j ≤ m) :
    (m.choose (j+1) : ℝ) * (j+1) = (m.choose j : ℝ) * ((m:ℝ)-j) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq m j)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj] at h
  exact h

private theorem choose_ratio (hi : i+2 ≤ m) :
    (m.choose i : ℝ)*m.choose (i+2) =
      (1-1/((i:ℝ)+2))*(1-1/((m:ℝ)-i))*((m.choose (i+1) : ℝ)*m.choose (i+1)) := by
  have ha := choose_succ_cast (m := m) (j := i) (by omega)
  have hb := choose_succ_cast (m := m) (j := i+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hb
  have hp : 0 < (m:ℝ)-i := sub_pos.mpr (by exact_mod_cast (show i < m by omega))
  have hq : 0 < (i:ℝ)+2 := by positivity
  have e : (m.choose (i+2) : ℝ) * ((i:ℝ)+2) =
      (m.choose (i+1) : ℝ) * ((m:ℝ)-i-1) := by linarith only [hb]
  have h₁ := congrArg (fun z : ℝ => z*(m.choose (i+2) : ℝ)*((i:ℝ)+2)) ha
  have h₂ := congrArg (fun z : ℝ => z*(m.choose (i+1) : ℝ)*((i:ℝ)+1)) e
  dsimp only at h₁ h₂
  field_simp
  linarith only [h₁,h₂]

private theorem binomial_step_iff (hi : i+2 ≤ m) :
    ((a i / (m.choose i : ℝ)^α) * (a (i+2) / (m.choose (i+2) : ℝ)^α) ≤
        (a (i+1) / (m.choose (i+1) : ℝ)^α)^2) ↔
      a i*a (i+2) ≤ (1-1/((i:ℝ)+2))^α * (1-1/((m:ℝ)-i))^α * a (i+1)^2 := by
  have h₀ : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ m)
  have h₁ : 0 < (m.choose (i+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ m)
  have h₂ : 0 < (m.choose (i+2) : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hp : (i:ℝ)+2 ≤ (m:ℝ) := by exact_mod_cast hi
  have hx : 0 ≤ 1-1/((i:ℝ)+2) := by
    have h := Nat.cast_nonneg (α := ℝ) i
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hy : 0 ≤ 1-1/((m:ℝ)-i) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hpow := Real.rpow_pos_of_pos h₁ α
  rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    ← Real.mul_rpow h₀.le h₂.le, choose_ratio hi,
    Real.mul_rpow (mul_nonneg hx hy) (mul_pos h₁ h₁).le, Real.mul_rpow hx hy,
    Real.mul_rpow h₁.le h₁.le, ← sq]
  rw [show a (i+1)^2 * ((1-1/((i:ℝ)+2))^α * (1-1/((m:ℝ)-i))^α *
        ((m.choose (i+1) : ℝ)^α)^2) =
      ((1-1/((i:ℝ)+2))^α * (1-1/((m:ℝ)-i))^α * a (i+1)^2) *
        ((m.choose (i+1) : ℝ)^α)^2 by ring]
  exact mul_le_mul_iff_left₀ (sq_pos_of_pos hpow)

theorem binomial_iff : BinomialBound α m a ↔ Powers α α 0 (m:ℝ) a := by
  constructor
  · intro h
    refine ⟨le_refl _, h.nn, h.interval, fun i hi => ?_, ?_⟩
    · exact_mod_cast h.cap i hi
    intro i _ hi
    rw [add_zero]
    by_cases hm : i+2 ≤ m
    · exact (binomial_step_iff hm).mp (h.step i hm)
    have hz : a (i+2) = 0 := by
      by_contra he
      exact hm (h.cap _ (lt_of_le_of_ne (h.nn _) (Ne.symm he)))
    have hh := h.cap _ hi
    have he : (m:ℝ)-i = 1 := by
      rw [show m=i+1 by omega,Nat.cast_add,Nat.cast_one]
      ring
    rw [hz,mul_zero,he,div_one,sub_self]
    have hx : 0 ≤ 1-1/((i:ℝ)+2) := by
      have := Nat.cast_nonneg (α := ℝ) i
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg le_rfl _)) (sq_nonneg _)
  · intro h
    refine ⟨h.nn,h.interval,fun i hi => ?_,?_⟩
    · exact_mod_cast h.cap i hi
    intro i hi
    rw [binomial_step_iff hi]
    have hx : (i:ℝ)+2 ≤ (m:ℝ) := by exact_mod_cast hi
    have hnn : 0 ≤ (1-1/((i:ℝ)+2))^α * (1-1/((m:ℝ)-i))^α * a (i+1)^2 := by
      have := Nat.cast_nonneg (α := ℝ) i
      apply mul_nonneg _ (sq_nonneg _)
      apply mul_nonneg <;> apply Real.rpow_nonneg <;>
        rw [sub_nonneg,div_le_iff₀ (by linarith)] <;> linarith
    rcases (h.nn i).eq_or_lt with e|hp
    · rwa [← e,zero_mul]
    rcases (h.nn (i+2)).eq_or_lt with e|hq
    · rwa [← e,mul_zero]
    have hs := h.interval (show i ≤ i+1 by omega) (by omega) hp hq
    simpa only [add_zero] using h.step i hp hs

theorem BinomialBound.convolve (ha : BinomialBound α m a) (hb : BinomialBound α n b)
    (hα : 0 ≤ α) (hα' : α ≤ 1) :
    BinomialBound α (m+n) (Patterns.Conv.convolve a b) := by
  rw [binomial_iff, Nat.cast_add]
  simpa only [zero_add] using
    (binomial_iff.mp ha).convolve (binomial_iff.mp hb) hα hα' hα hα'

end Patterns.Conv
