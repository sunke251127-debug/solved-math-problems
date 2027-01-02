import Patterns.AxisFlowBroadDamping

/-!
# One integrable bound on the whole compact tail

Inside the small arc retain the Gaussian decay of
the leading root. Outside it the same upper bound
works because the discarded term already covers
the full integrand.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadTail (u : ℝ) := (8*u^2+4)*bellWeight u

theorem CompactBand.read (h : CompactBand c z x m)
    (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) :
    |pulseRead c z x (1+1/10^12) u| ≤ Density.profile c.p x z*broadTail u+broadWaste c := by
  have hx := h.scan.center.1.1
  have hy := h.scan.center.1.2
  have hz := h.scan.data.weight
  have hs := h.scan.center.pulse_sd hz
  have ht := div_nonneg hu hs.le
  rcases le_total (1/20) ((m:ℝ)*(u/waveSD c z x)) with hl|hl
  · have hp := zero_le_one.trans h.scan.height
    have hn : 0 ≤ broadTail u := by unfold broadTail bellWeight; positivity
    exact (h.outside_read hu hh hl).trans (le_add_of_nonneg_left (mul_nonneg hp hn))
  obtain ⟨A,B,hq,hd,he⟩ := h.inner_split hu hh hl
  have hp := h.window.power_decay hu hl hq
  have ha := (hq.cut (show 0 < c.p from c.hp) hx hy hz).1.trans (wave_decay hy (arc_norm hx.le _)).2
  have hv := h.window.small_angle hl ht
  have hm := h.scan.leading_bound hp hd ha (hv.trans (by norm_num)) hq
  rw [mul_div_cancel₀ _ hs.ne'] at hm
  have hi := (Complex.abs_re_le_norm _).trans hm
  rw [abs_le]
  rw [abs_le] at he hi
  unfold broadTail
  constructor <;> linarith only [he.1,he.2,hi.1,hi.2]

def broadCap (u : ℝ) := (10*u^2-15)*bellWeight u
def broadPrimitive (u : ℝ) := -15*u*bellWeight u

theorem broad_derivative (u : ℝ) : HasDerivAt broadPrimitive (broadCap u) u := by
  have hd := ((hasDerivAt_id' u).const_mul (-15:ℝ)).mul (bell_weight_deriv u)
  convert hd using 1 <;> norm_num [broadPrimitive,broadCap] <;> ring

theorem broad_cap (hu : 10 ≤ u) : broadTail u ≤ broadCap u := by
  unfold broadTail broadCap
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hu 2]

theorem broad_cap_continuous : Continuous broadCap := by
  unfold broadCap bellWeight
  fun_prop

theorem broad_integral (hv : 10 ≤ v) :
    (∫ u in (10:ℝ)..v, broadCap u) ≤ 1/10^10 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => broad_derivative u) (broad_cap_continuous.intervalIntegrable _ _)]
  have hh : 0 ≤ v := by linarith only [hv]
  have he := circle_exp 33 (by norm_num : (↑(33:ℕ):ℝ) ≤ 10^2/3)
  unfold broadPrimitive bellWeight
  linarith only [he,mul_nonneg hh (Real.exp_pos (-(v^2/3))).le]

end Patterns.Weighted.AxisFlow
