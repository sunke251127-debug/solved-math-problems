import Patterns.TurningRegular
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regularity of positive real roots

The divided difference of an integer power is continuous even on the
diagonal and positive at equal positive arguments. Dividing by it
transfers the two-point law to the positive root.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Turning Filter Topology

def radical (e : ℕ) (x : ℝ) := x ^ ((e:ℝ)⁻¹)

def secant : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | e+1, x, y => x^e + y * secant e x y

variable {e : ℕ} {x t : ℝ} {F : Point → ℝ}

theorem radical_continuous (e : ℕ) : Continuous (radical e) :=
  Real.continuous_rpow_const (by positivity)

theorem radical_pos (e : ℕ) (hx : 0 < x) : 0 < radical e x :=
  Real.rpow_pos_of_pos hx _

theorem radical_pow (he : 0 < e) (hx : 0 ≤ x) : radical e x ^ e = x :=
  Real.rpow_inv_natCast_pow hx he.ne'

theorem secant_eq (x y : ℝ) (e : ℕ) :
    (x-y) * secant e x y = x^e - y^e := by
  induction e with
  | zero => simp [secant]
  | succ e ih =>
    rw [secant,pow_succ,pow_succ]
    linear_combination y * ih

theorem secant_cont (e : ℕ) {G H : Pair → ℝ} {p : Pair}
    (hg : ContinuousAt G p) (hh : ContinuousAt H p) :
    ContinuousAt (fun x => secant e (G x) (H x)) p := by
  induction e with
  | zero => exact continuousAt_const
  | succ e ih => exact (hg.pow e).add (hh.mul ih)

theorem secant_pos (he : 0 < e) (hx : 0 < x) : 0 < secant e x x := by
  induction e with
  | zero => omega
  | succ e ih =>
    rw [secant]
    have hh : 0 ≤ secant e x x := by
      rcases e.eq_zero_or_pos with rfl|hp
      · simp [secant]
      exact (ih hp).le
    exact add_pos_of_pos_of_nonneg (pow_pos hx _) (mul_nonneg hx.le hh)

theorem regular_radical (he : 0 < e) (h : Regular t F) (hp : 0 < F (origin t)) :
    Regular t (fun x => radical e (F x)) := by
  obtain ⟨r,s,hr,hs,hi⟩ := h.variation
  have hc := radical_continuous e
  let q (p : Pair) := secant e (radical e (F p.1)) (radical e (F p.2))
  have hq : ContinuousAt q (diagonal t) :=
    secant_cont e (hc.continuousAt.comp h.left) (hc.continuousAt.comp h.right)
  have hn : q (diagonal t) ≠ 0 := (secant_pos he (radical_pos e hp)).ne'
  refine ⟨h.near.mono fun _ hx => hc.continuousAt.comp hx,_,_,
    hr.div hq hn,hs.div hq hn,?_⟩
  filter_upwards [hi,hq.eventually_ne hn,h.left.eventually (lt_mem_nhds hp),
    h.right.eventually (lt_mem_nhds hp)] with p hi' hn' hl hr'
  have ht : (radical e (F p.1)-radical e (F p.2)) * q p = F p.1-F p.2 := by
    unfold q
    rw [secant_eq,radical_pow he hl.le,radical_pow he hr'.le]
  unfold slopeLaw at hi' ⊢
  simp only [Pi.div_apply]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff hn',ht,hi']

end Patterns.Weighted.CriticalOrder
