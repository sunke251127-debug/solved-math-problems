import Mathlib.Tactic.LinearCombination
import Patterns.DensityGeo

/-!
# Two rational bounds for a truncated geometric mean

Use the recurrence for p times the ratio
(1+q^p)/(1−q^p). Its determinant has constant sign
at every 0 < q < 1. The bounds below use no exponentials.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

def geomScale (q : ℝ) := (1+q)/(1-q)
def blockScale (p : ℕ) (q : ℝ) := p*geomScale (q^p)

theorem scale_above (hq : 0 < q) (hu : q < 1) : 1 < geomScale q := by
  rw [geomScale,lt_div_iff₀ (by linarith)]
  linarith

theorem block_pos (hp : 0 < p) (hq : 0 < q) (hu : q < 1) : 0 < blockScale p q :=
  mul_pos (Nat.cast_pos.mpr hp) (zero_lt_one.trans (scale_above
    (pow_pos hq p) (pow_lt_one₀ hq.le hu hp.ne')))

theorem block_next (hp : 0 < p) (hq : 0 < q) (hu : q < 1) :
    (blockScale p q + p*geomScale q)*blockScale (p+1) q =
    ((p:ℝ)+1)*(geomScale q*blockScale p q+p) := by
  have h₀ := sub_pos.mpr hu
  have h₁ := sub_pos.mpr (pow_lt_one₀ hq.le hu hp.ne')
  have h₂ := sub_pos.mpr (pow_lt_one₀ hq.le hu (Nat.succ_ne_zero p))
  rw [pow_succ] at h₂
  unfold blockScale geomScale
  rw [pow_succ,Nat.cast_succ]
  field_simp
  ring

theorem block_mono (hp : 0 < P) (ht : 1 < T) (hx : 0 < x)
    (h : (x+P*T)*y=(P+1)*(T*x+P)) (u v : ℝ) :
    (u+P*T*v)*y ≤ (P+1)*(T*u+P*v) ↔ x*v ≤ u := by
  have ht' : 0 < T := by linarith
  have hh : 0 < x+P*T := by positivity
  have hf : 0 < (P+1)*P*(T^2-1) :=
    mul_pos (by positivity) (by nlinarith only [ht,sq_nonneg (T-1)])
  have he : (x+P*T)*((u+P*T*v)*y-(P+1)*(T*u+P*v)) =
      (P+1)*P*(T^2-1)*(x*v-u) := by
    linear_combination (u+P*T*v)*h
  constructor
  · intro ha
    have hu := mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr ha)
    rw [he] at hu
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hu hf)
  intro ha
  have hu := mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr ha)
  rw [← he] at hu
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hu hh)

end Patterns.Weighted.AxisFlow
