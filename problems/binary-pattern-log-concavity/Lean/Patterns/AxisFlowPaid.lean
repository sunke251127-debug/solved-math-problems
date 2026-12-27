import Patterns.AxisFlowQuadraticDebit
import Patterns.AxisFlowEdgeCorrection

/-!
# The finite loss estimate under the first correction

After changing only the argument of the comparison
polynomial, the excess factor is bounded by the
unconditioned two-slot cost with a strict reserve.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

def margin (m : Model Z) (n i s : ℕ) :=
  (baseline m i+baseline m (i+1)+1)*((n:ℝ)-3/2*m.p*s)/(n:ℝ)^2

theorem paid_price (m : Model Z) (hp : m.p = (p:ℝ)) (h : Reserve p n (i+2) s)
    (hb : m.boundary ≤ 1) (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2)
    (hc : 0 ≤ Axis.firstCoeff p (i+2) m.z) (hs : s ≤ i+3)
    (hs' : m.boundary = 0 ∨ s ≤ i+2)
    (hy : monomers (bare m) (i+2) ≤ 8/5*m.p) :
    premium (bare m) (i+2)*(2*debit p n s ((i+2)*p)+
      4*monomers (bare m) (i+2)*debit p n s ((i+2)*p)^2) ≤ margin m n (i+1) s := by
  have hw : 4 ≤ m.p := by
    rw [hp]
    exact_mod_cast (by have := h.width; omega : 4 ≤ p)
  have ht := premium_nn (bare m) rfl (i+2)
  have hl := all_budget m hp hw hb hi hx hc hs hs'
  have hn := h.positive
  rw [hp] at hy
  rw [margin,hp,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.step_price hy) ht,
    mul_le_mul_of_nonneg_right hl h.remains]

theorem paid_loss (m : Model Z) (hp : m.p = (p:ℝ)) (h : Reserve p n (i+2) s)
    (hb : m.boundary ≤ 1) (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2)
    (hc : 0 ≤ Axis.firstCoeff p (i+2) m.z) (hs : s ≤ i+3)
    (hs' : m.boundary = 0 ∨ s ≤ i+2)
    (hy : monomers (bare m) (i+2) ≤ 8/5*m.p) :
    1+loss (i+2) (m.z/effective p n s ((i+2)*p)^2) ≤
      (1+scaleLoss m (i+2))*(1+margin m n (i+1) s) := by
  have hh := paid_price m hp h hb hi hx hc hs hs' hy
  rw [hp] at hy
  have he := tangent_shift (bare m) rfl h.debit_nn h.debit_lt (i+2) (h.small_shift hy)
  have hl := loss_nn m (i+2)
  have hu := he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh)
    (show 0 ≤ 1+scaleLoss (bare m) (i+2) from add_nonneg zero_le_one hl))
  rw [effective]
  have h' : (bare m).p = (p:ℝ) := hp
  rw [h'] at hu
  exact hu

end Patterns.Weighted.AxisFlow
