import Patterns.JointForm
import Mathlib.Tactic.LinearCombination

/-!
# A continuous divided difference in the weight

For a rational function of z and u regular at (t,0), the difference
between its values at (z,u) and (t,u) factors as z−t times a function
continuous at (t,0). Only elementary polynomial identities are used.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Filter Topology

variable {f g : ℝ × ℝ → ℝ} {t : ℝ}

private def Factors (t : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ d : ℝ × ℝ → ℝ, Continuous d ∧
    ∀ x : ℝ × ℝ, f x - f (t,x.2) = (x.1-t)*d x

private theorem Factors.const (a : ℝ) : Factors t (fun _ => a) :=
  ⟨continuous_const,fun _ => 0,continuous_const,fun _ => by simp⟩

private theorem Factors.add (hf : Factors t f) (hg : Factors t g) :
    Factors t (fun x => f x + g x) := by
  obtain ⟨h,d,hd,he⟩ := hf
  obtain ⟨k,q,hq,hi⟩ := hg
  refine ⟨h.add k,fun x => d x+q x,hd.add hq,fun x => ?_⟩
  rw [mul_add,← he,← hi]
  ring

private theorem Factors.mul (hf : Factors t f) (hg : Factors t g) :
    Factors t (fun x => f x * g x) := by
  obtain ⟨h,d,hd,he⟩ := hf
  obtain ⟨k,q,hq,hi⟩ := hg
  refine ⟨h.mul k,fun x => d x*g x + f (t,x.2)*q x,
    (hd.mul k).add ((h.comp (continuous_const.prodMk continuous_snd)).mul hq),fun x => ?_⟩
  rw [mul_add,← mul_assoc,← he,mul_left_comm _ (f _),← hi]
  ring

private theorem Factors.pow (hf : Factors t f) (n : ℕ) :
    Factors t (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Factors.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem single (p : ℚ[X]) : Factors t (fun x => aeval x.1 p) := by
  have hx : Factors t Prod.fst :=
    ⟨continuous_fst,fun _ => 1,continuous_const,fun _ => by simp⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [aeval_monomial]
    exact (Factors.const _).mul (hx.pow n)

private theorem double (p : Form) : Factors t (fun x => atPair x.1 x.2 p) := by
  have hx : Factors t Prod.snd :=
    ⟨continuous_snd,fun _ => 0,continuous_const,fun _ => by simp⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,pair_C,pair_X]
    exact (single a).mul (hx.pow n)

theorem Fraction.factor (q : Fraction) (h : atPair t 0 q.bot ≠ 0) :
    ∃ d : ℝ × ℝ → ℝ, ContinuousAt d (t,0) ∧
      ∀ᶠ x in 𝓝 (t,0), q.val x.1 x.2 - q.val t x.2 = (x.1-t)*d x := by
  let A := fun x : ℝ × ℝ => atPair t x.2 q.top
  let B := fun x : ℝ × ℝ => atPair t x.2 q.bot
  let C := fun x : ℝ × ℝ => atPair x.1 x.2 q.bot
  have hi : Continuous (fun x : ℝ × ℝ => (t,x.2)) := continuous_const.prodMk continuous_snd
  have ha : Continuous A := (continuous_pair q.top).comp hi
  have hb : Continuous B := (continuous_pair q.bot).comp hi
  have hc : Continuous C := continuous_pair q.bot
  obtain ⟨_,r,hr,hr'⟩ := double (t:=t) q.top
  obtain ⟨_,s,hs,hs'⟩ := double (t:=t) q.bot
  refine ⟨fun x => (r x*B x-A x*s x)/(C x*B x),
    ((hr.mul hb).sub (ha.mul hs)).continuousAt.div (hc.mul hb).continuousAt (mul_ne_zero h h),?_⟩
  filter_upwards [(hb.tendsto (t,0)).eventually_ne h,(hc.tendsto (t,0)).eventually_ne h]
    with x hx hy
  change atPair x.1 x.2 q.top / C x - A x / B x = _
  have hp : atPair x.1 x.2 q.top - A x = (x.1-t)*r x := hr' x
  have hq : C x - B x = (x.1-t)*s x := hs' x
  field_simp
  linear_combination B x * hp - A x * hq

end Patterns.Weighted.Joint
