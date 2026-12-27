import Patterns.AxisFlowFreeFloor

/-!
# The uncovered part of the endpoint cost

The first difference at the midpoint has a price
in terms of the two central binomials. The second
difference pays a fixed fraction of this price.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

def credit (p n s : ℕ) : ℝ := ((s:ℝ)-1)*(p-1)*(p-3)/(12*n)

def debit (p n s M : ℕ) : ℝ :=
  (1-credit p n s)*s/(2*((n:ℝ)-M-s))

theorem credit_le (hp : 4 ≤ p) (hs : 2 ≤ s)
    (hc : (s-1)*(p-1)*(p-3) ≤ 12*n) (hn : 0 < n) : credit p n s ≤ 1 := by
  rw [credit,div_le_iff₀ (by positivity),one_mul]
  have h : (((s-1)*(p-1)*(p-3):ℕ):ℝ) ≤ ((12*n:ℕ):ℝ) := by exact_mod_cast hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ s),
    Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 3 ≤ p)] at h
  push_cast at h
  exact h

theorem interior_credit (m : Model Z) (hp : 4 ≤ p) (hn : 0 < n)
    (ha : a+1 ≤ n) :
    (p:ℝ)*credit p n (s+2)*tier m p n 0 a (s+1) ≤
    (p:ℝ)*(p-1)*(p-3)/12*tier m p n 0 (a+1) s := by
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hh := mul_le_mul_of_nonneg_left (first_drop m ha p s)
    (show (0:ℝ) ≤ (p:ℝ)*(p-1)*(p-3) from
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 12*n by positivity)
  rw [credit,← mul_div_assoc,div_mul_eq_mul_div,
    mul_div_cancel₀ _ (by positivity : (12:ℝ)*n ≠ 0)]
  push_cast
  linarith only [hh]

theorem midpoint_price (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+p)) (hs : s+2 ≤ R) (hb : a+p ≤ M) :
    ((n:ℝ)-M-(s+2))*tier m p n 0 (a+p/2+1) (s+1) ≤
      ((s:ℝ)+2)*twin m p n a (s+2) p := by
  have hp' : 1 ≤ p := by omega
  have he := ha.earlier (by omega : a+p/2+1 ≤ a+p)
  have hl := order_reserve m hp hr (by omega : 0 ≤ R+1) he
    (by omega : s+1 ≤ R) (by rw [zero_mul]; omega : a+p/2+1+0*p ≤ M)
  have ht := tier_pos m hp' he (show s+1 ≤ 2*R by omega)
  have hu : tier m p n 0 (a+p/2+1) (s+2) ≤ twin m p n a (s+2) p := by
    rw [twin]
    linarith only [tier_decreasing m hp' he hs (by omega : a+p/2 ≤ a+p/2+1),
      tier_decreasing m hp' he hs (by omega : a+(p+1)/2 ≤ a+p/2+1)]
  push_cast at hl
  linarith only [hl,ht,mul_le_mul_of_nonneg_left hu (show 0 ≤ (s:ℝ)+2 by positivity)]

end Patterns.Weighted.AxisFlow
