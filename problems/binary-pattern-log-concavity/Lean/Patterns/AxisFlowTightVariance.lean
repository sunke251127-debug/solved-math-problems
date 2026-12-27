import Patterns.AxisFlowMeanReserve

/-!
# Variance costs in units of ps/n

At the current order the Pascal defect is at
most half the squared load per lattice unit. Raising
the order costs at most three eighths of p times the
load. The same variance bound pays both costs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem load_eq (h : 0 < n) (p s : ℕ) :
    loadFactor p n s*n = (p:ℝ)*s :=
  div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

theorem LongRange.variance (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r+1) (ha : a ≤ p) (hj : j ≤ s) :
    spread (tier m p n i a) j ≤ 9/32*(s:ℝ)*p^2 := by
  have hh := (variance_bound m h.hp h.hr hi (h.room hi ha) (hj.trans h.order_le)).2
  linarith only [hh,mul_le_mul_of_nonneg_right (h.slots hi) (sq_nonneg (p:ℝ))]

theorem load_defect (hn : 0 < n) (hl : 3/4*(n:ℝ) ≤ x)
    (hv : v ≤ 9/32*(s:ℝ)*p^2) (hd : (1-y)*x*(x+s) = (s:ℝ)*v) :
    1-loadFactor p n s^2/2 ≤ y := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hh : (3/4*(n:ℝ))^2 ≤ x*(x+s) := by
    rw [sq]
    exact mul_le_mul hl (hl.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) hx.le
  apply le_of_mul_le_mul_right _ (show 0 < x*(x+s) by positivity)
  have he := congrArg (fun a : ℝ => a^2) (load_eq hn p s)
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) s),hd,he,
    mul_le_mul_of_nonneg_left hh (sq_nonneg (loadFactor p n s))]

theorem LongRange.charge (h : LongRange p n r (s+1)) (m : Model Z) (hi : i ≤ r) :
    freeMean (tier m p n i 0) (s+1)+1-freeMean (tier m p n i 0) s ≤
      3/8*p*loadFactor p n (s+1) := by
  have hl := h.mean_floor m hi (Nat.zero_le _) (Nat.le_succ s)
  have hv := h.variance m (by omega : i ≤ r+1) (Nat.zero_le _) (Nat.le_succ s)
  have hh := h.toReserve.positive
  have hp : 0 < freeMean (tier m p n i 0) s := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ hp
  rw [spread] at hv
  have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) h.load_pos.le
  linarith only [hv,mul_le_mul_of_nonneg_left hl hu,
    congrArg ((p:ℝ) * ·) (load_eq hh p (s+1))]

end Patterns.Weighted.AxisFlow
