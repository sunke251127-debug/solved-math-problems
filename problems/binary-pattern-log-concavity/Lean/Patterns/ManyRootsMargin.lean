import Patterns.ManyRootsQuadratic

/-!
# A uniform margin for all scores from eleven

The constant term on the left retains at least 99 percent of
its unrestricted value. Keeping this contribution eliminates
all finite exceptions in the proof of the sign test.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots

variable {T e b L M U c : ℝ}

theorem length_fraction (hT : 22 ≤ T) (he : 4 ≤ e)
    (hL : L*((e+1)*(e+2)) = M*(T*(T-1)))
    (hU : U*((T+1)*(T+2)) = M*(e*(e-1))) :
    77/230*M^2 ≤ L*U := by
  have ht : 0 < T := by linarith only [hT]
  have hl : 0 < e := by linarith only [he]
  have h₁ : 462/552*((T+1)*(T+2)) ≤ T*(T-1) := by
    nlinarith only [hT,sq_nonneg (T-22)]
  have h₂ : 12/30*((e+1)*(e+2)) ≤ e*(e-1) := by
    nlinarith only [he,sq_nonneg (e-4)]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by nlinarith only [hT,sq_nonneg (T-22)])
  apply le_of_mul_le_mul_right _ (show 0 < ((e+1)*(e+2))*((T+1)*(T+2)) by positivity)
  calc
    _ = M^2 * ((462/552*((T+1)*(T+2)))*(12/30*((e+1)*(e+2)))) := by ring
    _ ≤ M^2 * ((T*(T-1))*(e*(e-1))) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg M)
    _ = (M*(T*(T-1)))*(M*(e*(e-1))) := by ring
    _ = _ := by rw [← hL,← hU]; ring

theorem slope_fraction (hT : 22 ≤ T) (he : 4 ≤ e) (hb : 9 ≤ b)
    (hM : 0 ≤ M) (hu : 0 ≤ U)
    (hU : U*((T+1)*(T+2)) = M*(e*(e-1)))
    (hc : (b-1)*((T-2)*(T-3)/2) ≤ c) :
    760/207*(M*b) ≤ c*U := by
  have ht : 0 < T := by linarith only [hT]
  have h₁ : 380/552*((T+1)*(T+2)) ≤ (T-2)*(T-3) := by
    nlinarith only [hT,sq_nonneg (T-22)]
  have h₂ : 8/9*b ≤ b-1 := by linarith only [hb]
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (by linarith only [hb])
  have h₄ : M*12 ≤ M*(e*(e-1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [he,sq_nonneg (e-4)]) hM
  have h₅ := mul_le_mul h₃ h₄ (by positivity)
    (mul_nonneg (by linarith only [hb]) (mul_nonneg
      (by linarith only [hT]) (by linarith only [hT])))
  apply le_of_mul_le_mul_right _ (show 0 < (T+1)*(T+2) by positivity)
  calc
    _ = (8/9*b)*(380/552*((T+1)*(T+2)))*(M*12)/2 := by ring
    _ ≤ (b-1)*((T-2)*(T-3))*(M*(e*(e-1)))/2 :=
      div_le_div_of_nonneg_right h₅ (by norm_num)
    _ = (b-1)*((T-2)*(T-3)/2)*(U*((T+1)*(T+2))) := by rw [hU]; ring
    _ ≤ c*(U*((T+1)*(T+2))) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem margin (hb : 9 ≤ b) (hM : 0 < M) (hu : 0 ≤ U) (hL : 100*b ≤ L)
    (ha : 77/230*M^2 ≤ L*U) (hc : 760/207*(M*b) ≤ c*U) :
    4*M^2*b < ((L-b)*b+c*M)*U := by
  have hv : 99/100*L ≤ L-b := by linarith only [hL]
  have ht : 99/100*(77/230*M^2) ≤ (L-b)*U :=
    calc
      _ ≤ 99/100*(L*U) := mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = 99/100*L*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hv hu
  have hb' : 0 < b := by linarith only [hb]
  have hw : 0 < M^2*b := by positivity
  linarith only [hw,mul_le_mul_of_nonneg_right ht (show 0 ≤ b by positivity),
    mul_le_mul_of_nonneg_right hc hM.le]

end Patterns.Weighted.ManyRoots
