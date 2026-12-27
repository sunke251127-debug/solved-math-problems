import Patterns.AxisPressureTaylor

/-!
# Monotone comparison with an arbitrary first length

For trial parameters between 8 and 15, the shifted power
of the trial radius increases with the integer length. Only
the first admissible length has to be evaluated.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {p B : ℕ} {c : ℝ}

theorem radius_gain (hp : 55 ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15) :
    4 * radius p c ≤ ((p:ℝ)-1)*(p-2)*(radius (p+1) c - radius p c) := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 ≤ ((p:ℝ)-1)*(p-2) := mul_nonneg (by linarith) (by linarith)
  apply le_trans (show 4*radius p c ≤ 4 by linarith [(radius_mem hp hc hc').2])
  rw [radius_diff hp,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hc h₁,hh,sq_nonneg ((p:ℝ)-55)]

theorem radius_step (hp : 55 ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15) :
    radius p c ^ (p-2) ≤ radius (p+1) c ^ (p+1-2) := by
  let a := radius p c
  let b := radius (p+1) c
  have ha : 0 ≤ a := (radius_mem hp hc hc').1.le
  have hh : 0 ≤ b-a := by
    have h₀ : 0 < c := by linarith
    change 0 ≤ radius (p+1) c - radius p c
    rw [radius_diff hp]
    positivity
  have he : 1 = a + ((p:ℝ)+1)*(b-a) := by
    change 1 = radius p c + ((p:ℝ)+1)*(radius (p+1) c - radius p c)
    rw [radius_diff hp,radius]
    have h₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp
    <;> ring
  have hk := quadratic_power ha (sub_nonneg.mp hh) (p-3)
  rw [show p-3+2 = p+1-2 by omega,Nat.cast_sub (by omega : 3 ≤ p),
    Nat.cast_ofNat] at hk
  apply le_trans _ hk
  change a^(p-2) ≤ _
  rw [show p-2 = p-3+1 by omega,pow_succ]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  have hg : 4*a ≤ ((p:ℝ)-1)*(p-2)*(b-a) := radius_gain hp hc hc'
  linarith only [mul_le_mul_of_nonneg_right hg hh,
    congrArg (fun r : ℝ => r*a) he]

theorem radius_lower (hB : 55 ≤ B) (hp : B ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 15) :
    radius B c ^ (B-2) ≤ radius p c ^ (p-2) := by
  induction p,hp using Nat.le_induction with
  | base => exact le_rfl
  | succ p hp ih => exact ih.trans (radius_step (hB.trans hp) hc hc')

end Patterns.Weighted.AxisPressure
