import Patterns.AxisFlowCentralPowers

/-!
# Even-slot comparison in the middle band

A nonzero initial edge can cost a quadratic reciprocal.
When the activity is above the endpoint threshold, or
there is no initial edge, no loss is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem Central.even_error (h : Central p n (2*j+2) s)
    (m : Model Z) (hm : m.boundary ≤ 1) :
    -(m.z^(2*j+1)*(5*(p:ℝ)^2)*tier m p n 0 (0+j*p+p) s^2) ≤
    deltaRow m p n (2*j+1) 0 s := by
  have hs := h.order
  have hr := h.right
  have he := (h.reserve.fewer (by omega : 2*j+5 ≤ 2*j+2+7)).delta_even
    m h.width (by omega) (by omega)
  have hg := base_nn m p n (0+j*p+p) s
  have hf := (h.endpoint.pair.fewer (by decide : 0 ≤ 3)).edge_bound m h.width (by omega) hm
  have ht := pow_nonneg m.hz (2*j)
  have hu := mul_nonneg m.hz hg
  have hx := mul_le_mul_of_nonneg_left hf (mul_nonneg ht hu)
  rw [pow_succ]
  linarith only [he,hx,mul_nonneg ht (sq_nonneg (m.z*tier m p n 0 (0+j*p+p) s))]

theorem Central.even_allowance (h : Central p n (2*j+2) s)
    (m : Model Z) (hz : m.z ≤ 5*(p:ℝ)^2) :
    m.z^(2*j+1)*(5*(p:ℝ)^2)*tier m p n 0 (0+j*p+p) s^2 ≤
    (1/(((2*j+2:ℕ):ℝ)*(((2*j+2:ℕ):ℝ)+2)))*tier m p n (2*j+2) 0 s^2 := by
  have hs := h.order
  have hl := h.left
  have he := mul_le_mul_of_nonneg_right (even_power (by omega : 128 ≤ 2*j+1) m.hz hz)
    (sq_nonneg (tier m p n 0 (0+j*p+p) s))
  have hh := he.trans (h.middle_square m)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  push_cast at hh ⊢
  linarith only [hh]

theorem Central.even (h : Central p n (2*j+2) s)
    (m : Model Z) (hm : m.boundary ≤ 1) :
    tier m p n (2*j+1) 0 s*tier m p n (2*j+3) 0 s ≤
    (1+1/(((2*j+2:ℕ):ℝ)*(((2*j+2:ℕ):ℝ)+2)))*tier m p n (2*j+2) 0 s^2 := by
  rcases le_total m.z (5*(p:ℝ)^2) with hz|hz
  · have he := h.even_error m hm
    rw [deltaRow] at he
    linarith only [he,h.even_allowance m hz]
  have he := sub_nonneg.mp (h.even_sign m hm (.inr hz))
  apply le_trans he
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

end Patterns.Weighted.AxisFlow
