import Patterns.AxisFlowTransportLong

/-!
# One estimate for both length regimes

The bound is stated for any positive cross products that inherit a rate comparison.
No division by a slice coefficient is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_distortion (hx : 1 ≤ x) :
    (4*(1+x)^2-1)^2 ≤ 16*x^2*(4*(1+x)^2) := by
  have hh : 1 ≤ 4*(1+x)^2 := by nlinarith
  have he : 4*(1+x)^2 ≤ 16*x^2 := by nlinarith
  linarith only [hh,mul_le_mul_of_nonneg_right he (show 0 ≤ 4*(1+x)^2 by positivity)]

theorem score_rate_distortion (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q+2*i ≤ s+1)
    (ht : t ≤ v) (hw : v ≤ t+p*i) (hu : q ≤ u)
    (hV : 0 < V) (hU : V ≤ U)
    (h : ∀ y : ℝ, 0 ≤ y → scoreRate p s q t ≤ y*scoreRate p s u v → U ≤ y*V) :
    (U-V)^2 ≤ 16*(((v:ℝ)-t)/(t+1:ℝ))^2*(U*V) := by
  let x := ((v:ℝ)-t)/(t+1:ℝ)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) (by positivity)
  have he : 1+x = ((v:ℝ)+1)/(t+1:ℝ) := by
    unfold x
    field_simp
    ring
  by_cases hl : x ≤ 1
  · refine ratio_majorant hV hU (h ((1+x)^4) ?_ ?_) (fourth_distortion hx hl)
    · positivity
    rw [he,← Nat.add_sub_of_le hu]
    exact score_rate_close hp hs (by omega) ht _
  have ht' : t ≤ p*i := by
    have hh : (t:ℝ)+1 < (v:ℝ)-t := by
      simpa only [one_mul] using (lt_div_iff₀ (by positivity : 0 < (t:ℝ)+1)).mp (lt_of_not_ge hl)
    have hv : t+t+1 < v := by
      exact_mod_cast (show (t:ℝ)+t+1 < v by linarith)
    omega
  refine ratio_majorant hV hU (h (4*(1+x)^2) ?_ ?_) (second_distortion (le_of_not_ge hl))
  · positivity
  rw [he]
  exact score_rate_far hp hq ht' ht _

end Patterns.Weighted.AxisFlow
