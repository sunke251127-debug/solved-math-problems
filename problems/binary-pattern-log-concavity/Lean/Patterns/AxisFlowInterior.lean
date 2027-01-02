import Patterns.AxisFlowBendCost
import Patterns.AxisFlowDisplacements

/-!
# The interior of the single-tile sum

Pair the p−1 interior offsets about the half-step.
Keep the exact quadratic contribution before treating
the unmatched endpoint p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem interior (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hb : Room p R n 0 (a+p)) (hs : s ≤ R)
    (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) :
    ((p:ℝ)-1)*(tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2)) +
      (p:ℝ)*(p-1)*(p-3)/12*tier m p n 0 (a+u+2) s ≤
    2*(∑ t ∈ range (p-1), tier m p n 0 (a+(t+1)) (s+2)) := by
  let f (t : ℕ) := tier m p n 0 (a+(t+1)) (s+2)
  have ht (t : ℕ) (h : t ∈ range (p-1)) :
      tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) +
        ((u:ℝ)-(t+1))*((v:ℝ)-(t+1))*tier m p n 0 (a+u+2) s ≤
      f t + f (p-1-1-t) := by
    have := mem_range.mp h
    have hh := symmetric_gain (t:=t+1) m hp hr hb hs he hu hv (by omega)
    rw [Nat.cast_succ,show p-(t+1)=p-1-1-t+1 by omega] at hh
    exact hh
  have hl := sum_le_sum ht
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one,← sum_mul,sum_add_distrib,sum_range_reflect f (p-1)] at hl
  have hm := tier_pos m (by omega : 1 ≤ p) (hb.earlier (by omega : a+u+2 ≤ a+p))
    (show s ≤ 2*R by omega)
  have hh := mul_le_mul_of_nonneg_right (displacement_sum hp he hu hv) hm.le
  change _ ≤ 2*(∑ t ∈ range (p-1), f t)
  linarith only [hl,hh]

end Patterns.Weighted.AxisFlow
