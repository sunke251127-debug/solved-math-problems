import Patterns.LongPatternMean

/-!
# Relative error with the word length kept in the inequality

A bound with radius d means n |x-y| ≤ d y. This formulation also
works at y = 0. Errors in a convex combination are measured
relative to the same baseline.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

structure Ratio (n d x y : ℝ) : Prop where
  lower : (n-d)*y ≤ n*x
  upper : n*x ≤ (n+d)*y

namespace Ratio

variable {x y u v n d e q : ℝ}

theorem refl (hd : 0 ≤ d) (hy : 0 ≤ y) : Ratio n d y y :=
  ⟨mul_le_mul_of_nonneg_right (sub_le_self _ hd) hy,
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) hy⟩

theorem mono (h : Ratio n d x y) (he : d ≤ e) (hy : 0 ≤ y) : Ratio n e x y :=
  ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left he n) hy).trans h.lower,
    h.upper.trans (mul_le_mul_of_nonneg_right (by linarith) hy)⟩

theorem compare (hd : 0 ≤ d) (hy : 0 ≤ y) (hc : u ≤ 3*y)
    (hl : (n-d)*y ≤ n*u) (hr : (n-d)*u ≤ n*y) : Ratio n (3*d) u y := by
  constructor
  · linarith only [hl,mul_nonneg hd hy]
  linarith only [hr,mul_le_mul_of_nonneg_left hc hd]

theorem trans_three (h : Ratio n d v u) (h' : Ratio n e u y) (hd : 0 ≤ d)
    (hc : u ≤ 3*y) : Ratio n (3*d+e) v y := by
  have hh := mul_le_mul_of_nonneg_left hc hd
  constructor
  · linarith only [h.lower,h'.lower,hh]
  linarith only [h.upper,h'.upper,hh]

theorem mix (hx : Ratio n d x y) (hv : Ratio n e v y)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Ratio n ((1-q)*d+q*e) ((1-q)*x+q*v) y := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.lower (sub_nonneg.mpr hq'),
      mul_le_mul_of_nonneg_left hv.lower hq]
  linarith only [mul_le_mul_of_nonneg_left hx.upper (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left hv.upper hq]

theorem mean {p a : ℕ} {f g : ℕ → ℝ} (he : 0 ≤ e)
    (h : ∀ i ≤ p, Ratio n d (f (a+i)) (g (a+i))) :
    Ratio n d (step p e f a) (step p e g a) :=
  ⟨step_le he (fun _ hi => (h _ hi).lower),step_le he (fun _ hi => (h _ hi).upper)⟩

end Ratio
end Patterns.Weighted.LongPattern
