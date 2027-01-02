import Patterns.AxisFlowEndpointCost

/-!
# Compensating the endpoint with the interior gain

A binomial identity relates the two consecutive
Pascal differences. This gives an explicit range
of lengths where a single tile incurs no loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

def Compensated (p n s : ℕ) : Prop :=
  12*n ≤ (s-1)*(p-1)*(p-3)

theorem first_drop (m : Model Z) (h : a+1 ≤ n) (p s : ℕ) :
    tier m p n 0 a (s+1)*((s:ℝ)+1) ≤ (n:ℝ)*tier m p n 0 (a+1) s := by
  rw [tier_zero m p n a _ (by omega),tier_zero m p n _ _ h,show n-a=n-(a+1)+1 by omega]
  have hh : (((n-(a+1)+1).choose (s+1)):ℝ)*((s:ℝ)+1) =
      (((n-(a+1):ℕ):ℝ)+1)*((n-(a+1)).choose s:ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (n-(a+1)) s).symm
  rw [hh]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n-(a+1)+1 ≤ n by omega))
    (by positivity)

theorem endpoint_paid (m : Model Z) (hp : 4 ≤ p) (hs : Compensated p n (s+2))
    (hb : Room p R n 0 (a+1)) :
    (p:ℝ)*tier m p n 0 a (s+1) ≤
    (p:ℝ)*(p-1)*(p-3)/12*tier m p n 0 (a+1) s := by
  have hn : 12*(n:ℝ) ≤ ((s:ℝ)+1)*(p-1)*(p-3) := by
    have h : 12*n ≤ (s+1)*(p-1)*(p-3) := hs
    have h' : ((12*n:ℕ):ℝ) ≤ (((s+1)*(p-1)*(p-3):ℕ):ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p)] at h'
    push_cast at h'
    exact h'
  have hu := first_drop m hb.le p s
  have ht : 0 ≤ tier m p n 0 (a+1) s := by rw [tier_zero _ _ _ _ _ hb.le]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) ht),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) p)]

end Patterns.Weighted.AxisFlow
