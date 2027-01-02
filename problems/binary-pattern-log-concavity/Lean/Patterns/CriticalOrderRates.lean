import Patterns.CriticalOrderMinima

/-!
# Power laws for both threshold sequences

Return to the original weight. If the first nonzero term is of
order e+1, the displacement is of order n^(-e) and the spacing
is of order n^(-e-1). Both constants are explicit.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

variable {t a b d L : ℝ} {N e : ℕ} {v : ℕ → ℝ}

theorem secant_diagonal (e : ℕ) (x : ℝ) : x * secant e x x = (e:ℝ) * x^e := by
  induction e with
  | zero => simp [secant]
  | succ e ih =>
    rw [secant,Nat.cast_succ,pow_succ]
    linear_combination x * ih

theorem secant_limit {f g : ℕ → ℝ} (e : ℕ) (hf : Tendsto f atTop (𝓝 L))
    (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun n => secant e (f n) (g n)) atTop (𝓝 (secant e L L)) := by
  induction e with
  | zero => exact tendsto_const_nhds
  | succ e ih => exact (hf.pow e).add (hg.mul ih)

theorem rate_pos (e : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < rateLength e a b :=
  div_pos (radical_pos e hb) (radical_pos e ha)

theorem rate_pow (he : 0 < e) (ha : 0 < a) (hb : 0 < b) :
    (rateLength e a b)^e = b/a := by
  rw [rateLength,div_pow,radical_pow he hb.le,radical_pow he ha.le]

theorem distance (t : ℝ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (h : Cuts 0 d N v (rateLength e a b)) :
    Tendsto (fun n : ℕ => (n:ℝ)^e*(weight t e (v n)-t)) atTop (𝓝 (b/a)) := by
  simpa only [weight,add_sub_cancel_left,sub_zero,mul_pow,rate_pow he ha hb] using
    h.displacement.pow e

theorem spacing_identity (n x y t : ℝ) (e : ℕ) :
    n^(e+1) * (weight t e x - weight t e y) =
      n^2*(x-y) * secant e (n*x) (n*y) := by
  have hm := secant_eq (n*x) (n*y) e
  rw [mul_pow,mul_pow] at hm
  rw [weight,weight,pow_succ]
  linear_combination -n * hm

theorem spacing (t : ℝ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (h : Cuts 0 d N v (rateLength e a b)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(e+1)*(weight t e (v n)-weight t e (v (n+1))))
      atTop (𝓝 ((e:ℝ)*(b/a))) := by
  have hf : Tendsto (fun n : ℕ => (n:ℝ)*v n) atTop (𝓝 (rateLength e a b)) := by
    simpa only [sub_zero] using h.displacement
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*v (n+1)) atTop (𝓝 (rateLength e a b)) := by
    have hh := (hf.comp (tendsto_add_atTop_nat 1)).sub (h.limit.comp (tendsto_add_atTop_nat 1))
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards with n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  have hi := h.spacing.mul (secant_limit e hf hg)
  rw [secant_diagonal,rate_pow he ha hb] at hi
  exact hi.congr (fun n => (spacing_identity _ _ _ t e).symm)

namespace Switches

variable {P K : ℕ} {c : Center} (h : Switches P K c t)

def failWeight (n : ℕ) := weight t h.e (h.v n)
def swapWeight (n : ℕ) := weight t h.e (h.w n)

theorem fail_rate :
    Tendsto (fun n : ℕ => (n:ℝ)^h.e*(h.failWeight n-t)) atTop (𝓝 (h.b/h.a)) :=
  distance t h.order_pos h.rate.pos h.pos h.firstCuts

theorem swap_rate :
    Tendsto (fun n : ℕ => (n:ℝ)^h.e*(h.swapWeight n-t))
      atTop (𝓝 ((((h.e:ℝ)+1)*h.b)/h.a)) :=
  distance t h.order_pos h.rate.pos (mul_pos (by positivity) h.pos) h.nextCuts

theorem fail_spacing :
    Tendsto (fun n : ℕ => (n:ℝ)^(h.e+1)*(h.failWeight n-h.failWeight (n+1)))
      atTop (𝓝 ((h.e:ℝ)*(h.b/h.a))) :=
  spacing t h.order_pos h.rate.pos h.pos h.firstCuts

theorem swap_spacing :
    Tendsto (fun n : ℕ => (n:ℝ)^(h.e+1)*(h.swapWeight n-h.swapWeight (n+1)))
      atTop (𝓝 ((h.e:ℝ)*((((h.e:ℝ)+1)*h.b)/h.a))) :=
  spacing t h.order_pos h.rate.pos (mul_pos (by positivity) h.pos) h.nextCuts

end Switches

end Patterns.Weighted.CriticalOrder
