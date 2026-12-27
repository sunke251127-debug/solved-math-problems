import Patterns.AxisFlowGeoPrice

/-!
# One variance threshold for both time ranges

Take the remaining length at the midpoint of the
last lattice cell. At most four extra slots are
allowed above the binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem slots_small (hs : 256 ≤ s) (hi : i ≤ s+4) :
    (i:ℝ) ≤ 65/64*s := by
  have ht : 64*(i:ℝ) ≤ 65*s := by exact_mod_cast (by omega : 64*i ≤ 65*s)
  linarith only [ht]

theorem VarianceLine.bound (h : VarianceLine p i q u v)
    (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4)
    (hq : 0 < q) (hu : q < 1) (ht : 9/40 ≤ timeScale p q)
    (hm : M = (timeScale p q+1/(p:ℝ)/2)*p*s)
    (hn : i*(p:ℝ)/2+47/200*p*s ≤ u+M) :
    s*v ≤ 12/25*M^2 := by
  have hp' : 0 < p := by omega
  have hi' := mul_le_mul_of_nonneg_right (slots_small hs hi)
    (show 0 ≤ (p:ℝ)^2*s by positivity)
  rcases le_total (timeScale p q) (17/40) with hw|hw
  · have he := mul_le_mul_of_nonneg_right (h.early hp hq hu ht hw) (Nat.cast_nonneg (α:=ℝ) s)
    have hu' := mul_le_mul_of_nonneg_right hn (show 0 ≤ (p:ℝ)*s by positivity)
    linarith only [hi',he,hu',sq_nonneg (M-83/240*(p:ℝ)*s),sq_nonneg ((p:ℝ)*s)]
  have he := mul_le_mul_of_nonneg_right (h.late hp hq hu hw) (Nat.cast_nonneg (α:=ℝ) s)
  have hf : 17/40*(p:ℝ)*s ≤ M := by
    rw [hm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hw.trans (le_add_of_nonneg_right (by positivity))) (by positivity)) (by positivity)
  linarith only [he,hi',pow_le_pow_left₀ (by positivity) hf 2,sq_nonneg ((p:ℝ)*s)]

theorem initial_displacement (hp : 55 ≤ p) (hq : 0 < q) (hu : q < 1)
    (ht : timeScale p q+1/(p:ℝ)/2=47/200) : 0 ≤ displacement p q := by
  have h := geometric_band hp hq hu
  have hl : 9/40 ≤ timeScale p q := by linarith only [ht,h.width]
  have hr : timeScale p q ≤ 17/40 := by linarith only [ht,h.mesh]
  have hh := early_price hp hq hu hl hr
  apply nonneg_of_mul_nonneg_right _ (show 0 < 732/1000*(p:ℝ) by
    have : 0 < p := by omega
    positivity)
  exact le_trans (add_nonneg (variance_nonneg (by omega) hq hu) (by positivity)) hh

end Patterns.Weighted.AxisFlow
