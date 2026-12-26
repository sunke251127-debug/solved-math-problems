import Patterns.TurningSlope
import Patterns.TurningLadder
import Patterns.TurningGlobal
import Patterns.ContactSmooth

/-!
# Transversality and the size of the derivative jump

For the first failure the difference from the reference has slope
asymptotic to -a/n. For a switch between lengths n and n+1, the
difference of their slopes is asymptotic to -a/n².
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

def branch (c : Center) (n : ℕ) (z : ℝ) := trial c z n
def delta (c : Center) (n : ℕ) (z : ℝ) := trial c z n - trial c z (n+1)
def excess (P K : ℕ) (c : Center) (n : ℕ) (z : ℝ) := trial c z n - reference P K z

variable {P K N n : ℕ} {c : Center} {t a d z : ℝ} {v w : ℕ → ℝ}

/-- Only the weight slope enters this limit. The slope in the
reciprocal length variable is allowed to vanish. -/
theorem Rate.sample {f : Fraction} {B : Point → ℝ} {u : ℕ → ℝ} {Q : ℕ → ℝ → ℝ}
    (h : Rate f t a) (hb : Regular t B)
    (hw : Tendsto w atTop (𝓝 t)) (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (Q n) (w n))
    (he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), Q n z = u n * test f B (z,invN n)) :
    Tendsto (fun n => deriv (Q n) (w n) / u n) atTop (𝓝 (-a)) := by
  obtain ⟨r,s,hr,_,hl⟩ := (regular_test f h.den hb).variation
  have h₀ : test f B (origin t) = 0 := by simp [test,origin,h.zero]
  have hz : Tendsto (fun z => test f B (z,0) / (z-t)) (𝓝[>] t) (𝓝 (-a)) := by
    simpa only [test,zero_mul,add_zero] using h.slope
  have ht := tendsto_nhds_unique (weight_slope h₀ hr hl) hz
  have hr' := hr.tendsto
  rw [ht] at hr'
  exact derivative_of_slopes hr' hl hw hu hd he

private theorem nearby (c : Center) (ht : 0 < t) (hw : Tendsto w atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), Identities c z n := by
  obtain ⟨M,hM⟩ := Joint.rectangle (p:=Identities c) (identities c ht)
  filter_upwards [hw.eventually (eventually_eventually_nhds.mpr hM),
    eventually_ge_atTop M] with n hh hn
  exact hh.mono fun _ hz => hz _ hn

theorem Rate.first_slope (h : Rate (quotient c) t a)
    (hc : Target P K c) (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : Tendsto v atTop (𝓝[>] t)) :
    Tendsto (fun n : ℕ => (n:ℝ) * deriv (excess P K c n) (v n)) atTop (𝓝 (-a)) := by
  have hlim := hv.mono_right nhdsWithin_le_nhds
  have hgt : ∀ᶠ n in atTop, t < v n := hv.eventually self_mem_nhdsWithin
  have hi := nearby c ht hlim
  have he : ∀ᶠ n in atTop, DifferentiableAt ℝ (excess P K c n) (v n) := by
    filter_upwards [hi,hgt,eventually_gt_atTop 0] with n hn hx hn'
    have hz := ht.trans hx
    have hp : 1 ≤ P := hc.length ▸ c.hp
    have hj : 1 ≤ firstOddAtLeast K := hc.score ▸ c.hk
    have hh := ((coeff_sign hp hj ht hr hz.le).2.mpr hx).le
    have hd : ¬corner P K (v n) :=
      (odd_active hp hz.le (odd_le_succ K) (firstOddAtLeast_odd K) hh).ne'
    exact (center_smooth (c:=resize c n hn') hn.self_of_nhds.support).sub (reference_smooth hz hd)
  have hh := h.sample (regular_one _ h.den) hlim (u:=invN)
    ((eventually_gt_atTop 0).mono (fun _ hn => (invN_pos hn).ne')) he
  have he' : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (v n), excess P K c n z =
      invN n * limitTest c (z,invN n) := by
    filter_upwards [hi,hgt] with n hn hx
    filter_upwards [hn,Ioi_mem_nhds hx] with z hz hz'
    have h' := hz.limit
    rw [hc.right ht hr (le_of_lt hz')] at h'
    exact h'
  simpa only [invN,one_div,div_inv_eq_mul,mul_comm] using hh he'

theorem Rate.next_slope (h : Rate (quotient c) t a)
    (ht : 0 < t) (hw : Tendsto w atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(n+1) * deriv (delta c n) (w n)) atTop (𝓝 (-a)) := by
  let u (n : ℕ) := invN n - invN (n+1)
  have hu : ∀ᶠ n in atTop, u n ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn =>
      (sub_pos.mpr (invN_anti hn (Nat.lt_succ_self n))).ne'
  have hp : Tendsto (fun n => (w n,n)) atTop (around t) := hw.prodMk tendsto_id
  have hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (delta c n) (w n) := by
    filter_upwards [hp.eventually (supported c ht),
      (shift t |>.comp hp).eventually (supported c ht),eventually_gt_atTop 0] with n hx hy hn
    exact (center_smooth (c:=resize c n hn) hx.1).sub
      (center_smooth (c:=resize c (n+1) (by omega)) hy.1)
  have he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), delta c n z = u n * adjacentTest c (z,invN n) :=
    (nearby c ht hw).mono fun _ hn => hn.mono fun _ hz => hz.adjacent
  apply (h.sample (regular_two _ h.den) hw hu hd he).congr'
  filter_upwards [eventually_gt_atTop 0,hu] with n hn hne
  apply (div_eq_iff hne).mpr
  simp only [u,invN,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem smooth (hz : z ∈ Icc t (t+d)) (hn : N ≤ n) :
    DifferentiableAt ℝ (branch c n) z :=
  center_smooth (c:=resize c n (h.start.trans_le hn)) (h.identities _ hz n hn).support

theorem first_slope :
    Tendsto (fun n : ℕ => (n:ℝ) * deriv (excess P K c n) (v n)) atTop (𝓝 (-a)) :=
  h.rate.first_slope h.target h.root_pos h.root (tendsto_nhdsWithin_iff.mpr
    ⟨h.firstCuts.limit,(eventually_ge_atTop N).mono fun n hn => (h.firstCuts.inside n hn).1⟩)

theorem next_slope :
    Tendsto (fun n : ℕ => (n:ℝ)*(n+1) * deriv (delta c n) (w n)) atTop (𝓝 (-a)) :=
  h.rate.next_slope h.root_pos h.nextCuts.limit

theorem transversal :
    ∀ᶠ n in atTop, deriv (branch c n) (w n) < deriv (branch c (n+1)) (w n) := by
  filter_upwards [h.next_slope.eventually_lt_const (neg_neg_of_pos h.rate.pos),
    eventually_ge_atTop N] with n hg hn
  have hx := Ioo_subset_Icc_self (h.nextCuts.inside n hn)
  have he := ((h.smooth hx hn).hasDerivAt.sub
    (h.smooth hx (hn.trans (Nat.le_succ _))).hasDerivAt).deriv
  apply sub_neg.mp
  rw [← he]
  exact neg_of_mul_neg_right hg (by positivity)

end Ladder
end Patterns.Weighted.Turning
