import TransitionPair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The reciprocal estimate for two exclusive sets of possible payers.
X and Y are H times the reciprocal charges. -/
namespace Screening.Transition
open Finset

theorem reciprocal {r s H X Y : ℝ} (hr : 0 < r) (hs : 0 < s)
    (bound : r+s ≤ H) (pay : r*X=H) (rev : s*Y=H) :
    1 ≤ X ∧ 1 ≤ Y ∧ 4 ≤ X+Y := by
  have p : 1 ≤ X := le_of_mul_le_mul_left (by linarith only [bound,pay,hs]) hr
  have q : 1 ≤ Y := le_of_mul_le_mul_left (by linarith only [bound,rev,hr]) hs
  refine ⟨p,q,le_of_mul_le_mul_left ?_ (mul_pos hr hs)⟩
  have e : r*s*(X+Y) = (r+s)*H := by
    calc r*s*(X+Y) = s*(r*X)+r*(s*Y) := by ring
         _ = (r+s)*H := by rw [pay,rev]; ring
  linarith only [e,mul_le_mul_of_nonneg_left bound (add_pos hr hs).le,sq_nonneg (r-s)]

theorem split_charge {u v H X Y : ℝ} (hv : 0 ≤ v) (hu : v ≤ u)
    (hn : u ≤ H) (p : 1 ≤ X) (q : 1 ≤ Y) (h : 4 ≤ X+Y) :
    max 0 (H*u-u*v*X) + max 0 (H*v-u*v*Y) ≤
        max (H*(u+v)-4*u*v) (H*u-u*v) := by
  have hp := mul_nonneg (hv.trans hu) hv
  have hi := mul_le_mul_of_nonneg_left hu (hv.trans (hu.trans hn))
  rw [← max_add_add_right]
  refine max_le ?_ ?_
  · rw [zero_add]
    apply le_trans _ (le_max_right _ _)
    exact max_le (by linarith only [mul_le_mul_of_nonneg_left (hu.trans hn) (hv.trans hu)])
      (by linarith only [hi,mul_le_mul_of_nonneg_left q hp])
  rw [← max_add_add_left]
  refine max_le ?_ ?_
  · exact le_trans (by linarith only [mul_le_mul_of_nonneg_left p hp]) (le_max_right _ _)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hp]) (le_max_left _ _)

theorem charge_at_two_sets {u v H L a b r s X Y : ℝ}
    (hr : 0 < r) (hs : 0 < s) (bound : r+s ≤ H) (pay : r*X=H) (rev : s*Y=H)
    (hv : 0 ≤ v) (hu : v ≤ u) (hn : u ≤ H)
    (na : 0 ≤ a) (nb : 0 ≤ b) (ha : a ≤ L) (hb : b ≤ L) :
    max 0 (H*u-u*v*X) + max 0 (H*v-u*v*Y) + inner H u v a b ≤ fine H L u v a b := by
  obtain ⟨p,q,h⟩ := reciprocal hr hs bound pay rev
  have v0 := charge_fine (L := L) ((add_pos hr hs).le.trans bound) (hv.trans hu) hv hn na nb ha hb
  linarith only [v0,split_charge hv hu hn p q h]

theorem positive_sum {ι : Type} (I : Finset ι) (rate : ℝ) (f : ι → ℝ)
    (unit : (∑ _i ∈ I, rate) = 1) :
    max 0 (1 - ∑ i ∈ I, f i) ≤ ∑ i ∈ I, max 0 (rate - f i) := by
  refine max_le (sum_nonneg fun i _ => le_max_left _ _) ?_
  rw [← unit,← sum_sub_distrib]
  exact sum_le_sum fun i _ => le_max_right _ _

end Screening.Transition
