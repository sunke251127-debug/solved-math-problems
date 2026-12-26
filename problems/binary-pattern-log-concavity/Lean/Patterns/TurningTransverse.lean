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

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem smooth (hz : z ∈ Icc t (t+d)) (hn : N ≤ n) :
    DifferentiableAt ℝ (branch c n) z :=
  center_smooth (c:=resize c n (h.start.trans_le hn)) (h.identities _ hz n hn).support

theorem first_slope :
    Tendsto (fun n : ℕ => (n:ℝ) * deriv (excess P K c n) (v n)) atTop (𝓝 (-a)) := by
  have he : ∀ᶠ n in atTop, DifferentiableAt ℝ (excess P K c n) (v n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx := h.firstCuts.inside n hn
    have hz := h.root_pos.trans hx.1
    have hj : 1 ≤ firstOddAtLeast K := h.target.score ▸ c.hk
    have hc := ((coeff_sign h.hp hj h.root_pos h.root hz.le).2.mpr hx.1).le
    have hh : ¬corner P K (v n) :=
      (odd_active h.hp hz.le (odd_le_succ K) (firstOddAtLeast_odd K) hc).ne'
    exact (h.smooth (Ioo_subset_Icc_self hx) hn).sub (reference_smooth hz hh)
  have hh := (h.rate.both h.pos).1.derivative h.firstCuts.limit (u:=invN)
    ((eventually_ge_atTop N).mono (fun _ hn => (invN_pos (h.start.trans_le hn)).ne')) he
  have ht : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (v n), excess P K c n z =
      invN n * limitTest c (z,invN n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx := h.firstCuts.inside n hn
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
    have hr := (h.identities z hz n hn).limit
    rw [h.target.right h.root_pos h.root hz.1] at hr
    exact hr
  simpa only [invN,one_div,div_inv_eq_mul,mul_comm] using hh ht

theorem next_slope :
    Tendsto (fun n : ℕ => (n:ℝ)*(n+1) * deriv (delta c n) (w n)) atTop (𝓝 (-a)) := by
  let u (n : ℕ) := invN n - invN (n+1)
  have hu : ∀ᶠ n in atTop, u n ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn =>
      (sub_pos.mpr (invN_anti hn (Nat.lt_succ_self n))).ne'
  have hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (delta c n) (w n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx := Ioo_subset_Icc_self (h.nextCuts.inside n hn)
    exact (h.smooth hx hn).sub (h.smooth hx (hn.trans (Nat.le_succ _)))
  have he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), delta c n z = u n * adjacentTest c (z,invN n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx := h.nextCuts.inside n hn
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
    exact (h.identities z hz n hn).adjacent
  apply ((h.rate.both h.pos).2.derivative h.nextCuts.limit hu hd he).congr'
  filter_upwards [eventually_gt_atTop 0,hu] with n hn hne
  apply (div_eq_iff hne).mpr
  simp only [u,invN,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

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
