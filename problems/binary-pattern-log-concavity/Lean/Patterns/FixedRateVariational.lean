import Patterns.FixedRateTangent
import Patterns.FixedRateMoment

/-!
# A zero of the moment gives a strict global maximum

Write the test point as q²u. Compare q^(2i) with
its tangent after division by q^m, taking m=P−2.
The moment cancels the entire linear contribution.
The constant term gives strictness at every other point.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Finset

variable {P m : ℕ} {u v q : ℝ}

theorem tangent_row (hp : 1 ≤ P) (hm : 1 ≤ m) (hu : 0 ≤ u)
    (hq : 0 ≤ q) (he : q ≠ 1) :
    q^m*(geometric P u+(q-1)*moment P m u) < geometric P (q^2*u) := by
  rw [geometric,moment,geometric,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨0,mem_range.mpr hp,?_⟩
  · have ha := mul_le_mul_of_nonneg_right (tangent_compare hq m (2*i)) (pow_nonneg hu i)
    rw [mul_pow,← pow_mul]
    push_cast at ha
    linarith only [ha]
  simp only [Nat.cast_zero,mul_zero,zero_sub,pow_zero,mul_one]
  linarith only [tangent_strict hq he hm]

theorem tangent_bound (hp : 3 ≤ P) (hu : 0 < u) (hq : 0 ≤ q)
    (he : q ≠ 1) (hz : moment P (P-2) u=0) :
    objective P (q^2*u) < objective P u := by
  have hP : 1 ≤ P := by omega
  have ha := tangent_row hP (by omega : 1 ≤ P-2) hu.le hq he
  rw [hz,mul_zero,add_zero] at ha
  have h₁ := geometric_pos hP hu.le
  have h₂ := geometric_pos hP (show 0 ≤ q^2*u by positivity)
  have hb := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ ha (by positivity) (by decide : (2:ℕ) ≠ 0))
    (show 0 < 4*u^(P-2) by positivity)
  rw [objective,objective,div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow,← pow_mul,Nat.mul_comm 2 (P-2),pow_mul]
  linarith only [hb]

theorem moment_max (hp : 3 ≤ P) (hu : 0 < u) (hz : moment P (P-2) u=0)
    (hv : 0 ≤ v) (he : v ≠ u) : objective P v < objective P u := by
  let q := Real.sqrt (v/u)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hx : q^2*u=v := by
    unfold q
    rw [Real.sq_sqrt (div_nonneg hv hu.le),div_mul_cancel₀ _ hu.ne']
  have hn : q ≠ 1 := by
    intro h
    rw [h,one_pow,one_mul] at hx
    exact he hx.symm
  rw [← hx]
  exact tangent_bound hp hu hq hn hz

theorem moment_unique (hp : 3 ≤ P) (hu : 0 < u) (hv : 0 < v)
    (hu' : moment P (P-2) u=0) (hv' : moment P (P-2) v=0) : u=v := by
  by_contra h
  exact (moment_max hp hu hu' hv.le (Ne.symm h)).not_ge (moment_max hp hv hv' hu.le h).le

end Patterns.Weighted.FixedRate
