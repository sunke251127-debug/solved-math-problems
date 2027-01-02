import Patterns.AxisFlowHighVariance

/-!
# The cost of changing the binomial order

Dividing the variance by the order gives
a small bound even after rounding all constants
upwards. Only the last change of order is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.scaled_variance (H : HighRow m p n r s)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    spread (tier m p n i a) h ≤ 1/25000000*(s:ℝ)*p^2 := by
  linarith only [H.variance ha hh,mul_le_mul_of_nonneg_right H.order_real (sq_nonneg (p:ℝ))]

theorem HighRow.charge (H : HighRow m p n r (s+1)) (hi : i ≤ r) :
    freeMean (tier m p n i 0) (s+1)+1-freeMean (tier m p n i 0) s ≤
      1/10000000*(p:ℝ)*loadFactor p n (s+1) := by
  have ha := high_origin p (hi.trans (Nat.le_succ r))
  have hl := H.free m ha (Nat.le_succ s)
  have hv := H.scaled_variance ha (Nat.le_succ s)
  have hh := H.positive
  have hp : 0 < freeMean (tier m p n i 0) s := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ hp
  rw [spread] at hv
  have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) H.load.1.le
  linarith only [hv,mul_le_mul_of_nonneg_left hl hu,
    congrArg ((p:ℝ) * ·) (load_eq hh p (s+1)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (s+1)) (sq_nonneg (p:ℝ))]

theorem high_defect (H : HighRange p n r s) (hl : 16/25*(n:ℝ) ≤ x)
    (hv : v ≤ 1/25000000*(s:ℝ)*p^2) (hd : (1-y)*x*(x+s) = (s:ℝ)*v) :
    1-loadFactor p n s/10000000 ≤ y := by
  have hn := H.positive
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hh : (16/25*(n:ℝ))^2 ≤ x*(x+s) := by
    rw [sq]
    exact mul_le_mul hl (hl.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) hx.le
  apply le_of_mul_le_mul_right _ (show 0 < x*(x+s) by positivity)
  have he := congrArg (fun a : ℝ => a^2) (load_eq hn p s)
  have ht := H.load.1.le
  have hu := mul_le_mul_of_nonneg_left H.load.2 ht
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) s),hd,he,
    mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_right hu (sq_nonneg (n:ℝ)),
    mul_nonneg ht (sq_nonneg (n:ℝ))]

end Patterns.Weighted.AxisFlow
