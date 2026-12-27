import Patterns.AxisFlowAdvance

/-!
# Cost of changing binomial order

A variance charge is paid once at the lower slot count.
It is strictly less than the guaranteed decrease over
two increments. The remaining decrease covers p/8.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem tier_upper (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) : freeMean (tier m p n i a) s ≤ n := by
  induction i with
  | zero =>
    rw [empty_mean m (by omega : 1 ≤ p) ha (show s ≤ 2*R by omega)]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.sub_le n a)
  | succ i ih =>
    have hi' : i ≤ R := by omega
    exact ((interlace m hp hr hi' n).2.bounds (by omega) ha hs).2.trans
      (ih hi' (ha.fewer (by omega)))

theorem order_charge (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) :
    freeMean (tier m p n i a) (s+1) + 1 - freeMean (tier m p n i a) s ≤ (p:ℝ)/7 := by
  obtain ⟨hl,_,hv⟩ := (interlace m hp hr hi n).1 ha hs
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hi' : (i:ℝ) ≤ R := by exact_mod_cast hi
  have hu : 7/4*(R:ℝ)*p ≤ freeMean (tier m p n i a) s := by
    linarith only [hl,mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) R)]
  have hh : 0 < freeMean (tier m p n i a) s := by
    have hr₀ : (0:ℝ) < R := by linarith
    have hp₀ : (0:ℝ) < p := by linarith
    exact lt_of_lt_of_le (by positivity) hu
  apply le_of_mul_le_mul_left _ hh
  rw [spread] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hi' (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) p)]

theorem gain (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : Room p R n (i+2) a) (hs : s+1 ≤ R) :
    freeMean (tier m p n (i+2) a) (s+1) + (p:ℝ)/8 <
      freeMean (tier m p n i a) s := by
  have hh := two_advance m hp hr hi ha hs
  have hl := order_charge m hp hr (by omega : i ≤ R)
    (ha.fewer (by omega)) (by omega : s ≤ R)
  linarith only [hh,hl,Nat.cast_nonneg (α:=ℝ) p]

end Patterns.Weighted.AxisFlow
