import Patterns.AxisFlowTransportDirectLength

/-!
# A sharper linear bound at large widths

Use both saved length units with the existing four-term floor.
No additive constant is needed in this range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem direct_wide_hits (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (ha : 0 ≤ A) (he : 200*((c.p:ℝ)-2)^2 ≤ A*((c.p:ℝ)-1)^4) : OffHits c A 0 := by
  have hp' : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have hp5 : 5 ≤ c.p := by omega
  have hh : 0 < (c.p:ℝ)-1 := by linarith only [hp']
  have hu : EdgeRate c.p A := by
    right
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    linarith only [he,hp',sq_nonneg ((c.p:ℝ)-15)]
  apply direct_off hp5 (by omega) ha le_rfl hu
  apply direct_by_length hp5 ha
  intro q t _ hq
  have hs := (slot_range c).2.1
  have hm : ((c.k:ℝ)+1)*(q+1) ≤ ((orderAt c:ℝ)+1)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hs)
      (by exact_mod_cast (show q+1 ≤ orderAt c+1 by omega)) (by positivity) (by positivity)
  have hl := mul_le_mul_of_nonneg_left (four_floor hp (hk.trans hs) q t) ha
  unfold boxScale at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg ((c.p:ℝ)-2)),
    mul_le_mul_of_nonneg_right he (sq_nonneg ((orderAt c:ℝ)+1))]

theorem direct_wide_gap (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(200*((c.p:ℝ)-2)^2/((c.p:ℝ)-1)^4*z) ≤ c.gap z := by
  have hp' : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have hh : 0 < (c.p:ℝ)-1 := by linarith only [hp']
  have ha : 0 ≤ 200*((c.p:ℝ)-2)^2/((c.p:ℝ)-1)^4 := by positivity
  have he : 200*((c.p:ℝ)-2)^2 ≤ 200*((c.p:ℝ)-2)^2/((c.p:ℝ)-1)^4*((c.p:ℝ)-1)^4 := by
    rw [div_mul_cancel₀ _ (by positivity)]
  simpa only [zero_div,add_zero] using (direct_wide_hits hp hk ha he).gap ha le_rfl hz hi

end Patterns.Weighted.AxisFlow
