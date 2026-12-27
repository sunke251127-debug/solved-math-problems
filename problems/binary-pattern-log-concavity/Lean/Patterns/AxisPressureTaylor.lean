import Patterns.AxisPressureChoose

/-!
# A quadratic bound that keeps the two shifted powers

The trial condition involves the (p−2)-nd power. Retaining
the positive second-order term in a power increment allows
us to compare these shifted powers directly.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {a b c : ℝ} {p : ℕ}

theorem quadratic_power (ha : 0 ≤ a) (hb : a ≤ b) (n : ℕ) :
    a^n * (a^2 + ((n:ℝ)+2)*a*(b-a) +
      ((n:ℝ)+2)*(n+1)/2*(b-a)^2) ≤ b^(n+2) := by
  have hb' := ha.trans hb
  induction n with
  | zero => push_cast; apply le_of_eq; ring
  | succ n ih =>
    have hh := sub_nonneg.mpr hb
    have hq : 0 ≤ a^n * ((n:ℝ)+2)*(n+1)*(b-a)^3 := by positivity
    rw [Nat.cast_succ,pow_succ a,show n+1+2=n+2+1 by omega,pow_succ b (n+2)]
    linarith only [mul_le_mul_of_nonneg_right ih hb',hq]

def radius (p : ℕ) (c : ℝ) := 1-c/p

theorem radius_mem (hp : 55 ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15) :
    0 < radius p c ∧ radius p c < 1 := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < c := by linarith
  unfold radius
  rw [sub_pos,div_lt_iff₀ h₀]
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem radius_diff (hp : 55 ≤ p) (c : ℝ) :
    radius (p+1) c - radius p c = c/((p:ℝ)*(p+1)) := by
  have h₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold radius
  rw [Nat.cast_succ]
  field_simp
  <;> ring

end Patterns.Weighted.AxisPressure
