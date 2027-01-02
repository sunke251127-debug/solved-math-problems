import Patterns.FifthEndpoint
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# A sign rule for comparing consecutive word lengths

The coefficients in x are polynomials in the reciprocal weight u.
All terms of positive degree in u have nonnegative coefficients.
At each fixed u their signs can change at most once as the power of
x increases. Horner evaluation then propagates a nonpositive sign to
all larger positive x. This is the only root-counting argument needed.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Horner
open Set

structure Row where
  a : ℤ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  i : ℕ
  j : ℕ

def eval (r : Row) (u : ℝ) : ℝ :=
  r.a + r.b*u + (r.c*u^2 + r.d*u^3 + r.e*u^4 + r.f*u^5 +
    r.g*u^6 + r.h*u^7 + r.i*u^8 + r.j*u^9)

def sum : List Row → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a::s, x, u => eval a u + x * sum s x u

/-- The sign implication is local to adjacent degrees in x. -/
def Linked (u : ℝ) : Row → List Row → Prop
  | _, [] => True
  | a, b::s => (eval a u ≤ 0 → eval b u ≤ 0) ∧ Linked u b s

variable {x y u : ℝ} {a b : Row} {s : List Row}

theorem eval_mono (a : Row) : MonotoneOn (eval a) (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  unfold eval
  gcongr

theorem eval_strict (h : 0 < a.b) : StrictMonoOn (eval a) (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have hb : 0 < (a.b:ℝ) := by exact_mod_cast h
  unfold eval
  apply add_lt_add_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left hxy hb) _)
  gcongr

theorem link_at {c : ℝ} (hc : 0 ≤ c) (ha : 0 < eval a c) (hb : eval b c < 0)
    (hu : 0 ≤ u) (h : eval a u ≤ 0) : eval b u ≤ 0 := by
  have h' : u < c := lt_of_not_ge fun e => h.not_gt (ha.trans_le (eval_mono a hc hu e))
  exact (eval_mono b hu hc h'.le).trans hb.le

theorem sum_continuous (s : List Row) (x : ℝ) : Continuous (sum s x) := by
  induction s with
  | nil => exact continuous_const
  | cons a s ih =>
    have he : Continuous (eval a) := by unfold eval; fun_prop
    exact he.add (continuous_const.mul ih)

theorem sum_mono (s : List Row) (hx : 0 ≤ x) : MonotoneOn (sum s x) (Ici 0) := by
  induction s with
  | nil => exact fun _ _ _ _ _ => le_rfl
  | cons a s ih =>
    intro u hu v hv huv
    exact add_le_add (eval_mono a hu hv huv) (mul_le_mul_of_nonneg_left (ih hu hv huv) hx)

theorem sum_strict (s : List Row) (ha : 0 < a.b) (hx : 0 ≤ x) :
    StrictMonoOn (sum (a::s) x) (Ici 0) := by
  intro u hu v hv huv
  exact add_lt_add_of_lt_of_le (eval_strict ha hu hv huv)
    (mul_le_mul_of_nonneg_left (sum_mono s hx hu hv huv.le) hx)

private theorem tail_nonpos (hl : Linked u a s) (hx : 0 ≤ x) (ha : eval a u ≤ 0) :
    sum (a::s) x u ≤ 0 := by
  induction s generalizing a with
  | nil => simpa [sum] using ha
  | cons b s ih =>
    exact add_nonpos ha (mul_nonpos_of_nonneg_of_nonpos hx (ih hl.2 (hl.1 ha)))

theorem propagate (hl : Linked u a s) (hx : 0 < x) (hxy : x < y)
    (h : sum (a::s) x u ≤ 0) : sum (a::s) y u ≤ sum (a::s) x u := by
  induction s generalizing a with
  | nil => simp [sum]
  | cons b s ih =>
    have ht : sum (b::s) x u ≤ 0 := by
      rcases le_or_gt (eval a u) 0 with ha|ha
      · exact tail_nonpos hl.2 hx.le (hl.1 ha)
      exact le_of_not_gt fun e => h.not_gt (add_pos ha (mul_pos hx e))
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (ih hl.2 ht) (hx.trans hxy).le).trans
      (mul_le_mul_of_nonpos_right hxy.le ht))

theorem negative_after (hl : Linked u a (b::s)) (ha : 0 < eval a u)
    (hx : 0 < x) (hxy : x < y) (h : sum (a::b::s) x u ≤ 0) : sum (a::b::s) y u < 0 := by
  have ht : sum (b::s) x u < 0 := lt_of_not_ge fun e => h.not_gt
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hx.le e))
  have hle := mul_le_mul_of_nonneg_left (propagate hl.2 hx hxy ht.le) (hx.trans hxy).le
  exact lt_of_lt_of_le (add_lt_add_right (hle.trans_lt (mul_lt_mul_of_neg_right hxy ht)) _) h

end Patterns.Weighted.Fifth.Horner
