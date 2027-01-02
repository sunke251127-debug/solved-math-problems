import Patterns.AxisFlowEllipsePowers

/-!
# A score-independent power bound

Take the first 276 powers at the reference count
278. Taking the square root leaves a polynomial
of degree 138 in the variance cost.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem ellipse_fixed (hr : 278 ≤ r) (hv : 0 ≤ v)
    (hh : ‖A‖^2*(1+v/(r:ℝ)) ≤ 1) :
    ‖A‖^(r-1)*(1+v/278)^138 ≤ 1 := by
  have ha : ‖A‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (le_mul_of_one_le_right (sq_nonneg ‖A‖)
      (le_add_of_nonneg_right (by positivity : 0 ≤ v/(r:ℝ)))).trans hh
  have ht := ellipse_power_lower hv (by decide : 0 < 278) (by decide : 2 ≤ 278) hr
  change (1+v/((278:ℕ):ℝ))^276 ≤ _ at ht
  rw [Nat.cast_ofNat] at ht
  have hm := pow_le_one₀ (by positivity) hh (n:=r-2)
  rw [mul_pow,← pow_mul, mul_comm 2 (r-2),pow_mul] at hm
  have hu := (mul_le_mul_of_nonneg_left ht (sq_nonneg (‖A‖^(r-2)))).trans hm
  have he : ‖A‖^(r-2)*(1+v/278)^138 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,← pow_mul (1+v/278),one_pow]
    exact hu
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg _) ha (show r-2 ≤ r-1 by omega))
    (by positivity : 0 ≤ (1+v/278)^138)).trans he

theorem SaddlePoint.chord_power (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (hv : 0 ≤ v) (ht : v/(slotsAt c:ℝ) ≤
      ellipseChord c.p |t|^2*Density.spread c.p x (Density.share c.p x z))
    (hl : (c.p:ℝ)*|t| ≤ 2*Real.pi)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A‖^(slotsAt c-1)*(1+v/278)^138 ≤ 1 ∧
    ‖B‖^(slotsAt c-1)*(1+v/278)^138 ≤ 1 := by
  have hr := hk.trans (slot_range c).1
  obtain ⟨ha,hb⟩ := h.chord hl hh
  have he := add_le_add (le_refl (1:ℝ)) ht
  exact ⟨ellipse_fixed hr hv ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ha),
    ellipse_fixed hr hv ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans hb)⟩

end Patterns.Weighted.AxisFlow
