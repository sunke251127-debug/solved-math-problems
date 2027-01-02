import Patterns.AxisFlowHighInduction

/-!
# A variance estimate independent of the number of slots

In this range the high activity confines the
consumption to a bounded neighborhood of half
the total width. This proves the first mean test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.variance (H : HighRow m p n r s)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    spread (tier m p n i a) h ≤ 40000000000*(p:ℝ)^2 := by
  have ht := H.moment ha hh
  unfold HighMoment at ht
  exact (le_trans (le_add_of_nonneg_right (sq_nonneg _)) ht).trans
    (mul_le_mul_of_nonneg_right (H.ceiling ha.1) (sq_nonneg _))

theorem HighRow.distance (H : HighRow m p n r s)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    |freeMean (tier m p n i a) h-highCenter p n i a h| ≤ 200000*(p:ℝ) :=
  high_distance (Nat.cast_nonneg p) (H.spread_nn m ha hh) (H.ceiling ha.1) (H.moment ha hh)

theorem HighRow.right_mean (H : HighRow m p n r s) :
    freeMean (tier m p n (r+1) 0) s ≤ (n:ℝ)-49/100*((p:ℝ)*s) := by
  have hm := (abs_le.mp (H.distance (high_origin p (le_refl (r+1))) le_rfl)).2
  unfold highCenter at hm
  push_cast at hm
  have hs : (s:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast H.upper
  linarith only [hm,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left H.order_real (Nat.cast_nonneg p),
    Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) s]

end Patterns.Weighted.AxisFlow
