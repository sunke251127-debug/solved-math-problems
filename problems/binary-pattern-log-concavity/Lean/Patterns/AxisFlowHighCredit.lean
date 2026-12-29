import Patterns.AxisFlowHighRoom

/-!
# The size of the second difference

The width range makes the second-difference
gain at least 1.47 times the loading times the
first difference. The estimate is uniform in
the preceding delay.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.credit (h : HighRange p n r s) :
    12*(147/100)*((p:ℝ)*s) ≤ ((p:ℝ)^2-4)*((s:ℝ)-1) := by
  have hs : 999/1000*(s:ℝ) ≤ (s:ℝ)-1 := by linarith only [h.order_real]
  have hp : 177/10*(p:ℝ) ≤ (p:ℝ)^2-4 := by
    linarith only [sq_nonneg ((p:ℝ)-18),h.width_real]
  have ht := mul_le_mul hp hs (by positivity) (by linarith only [hp,h.width_real])
  linarith only [ht,show 0 ≤ (p:ℝ)*s by positivity]

theorem HighRange.gain (h : HighRange p n r s) (hN : 3 ≤ N) (hn : N ≤ n) :
    147/100*loadFactor p n s*highChoose (N-1) (s-1) ≤
      ((p:ℝ)^2-4)/12*highChoose (N-2) (s-2) := by
  have hs := h.s_pos
  have hw := h.positive
  have hh := high_difference (show 1 ≤ s-1 by omega) (show 1 ≤ N-1 by omega)
  rw [show s-1-1=s-2 by omega,show N-1-1=N-2 by omega,
    Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hh
  have ht : ((s:ℝ)-1)*highChoose (N-1) (s-1) ≤ (n:ℝ)*highChoose (N-2) (s-2) :=
    hh.ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : N-1 ≤ n))
      (high_choose_pos _ _))
  have hp : 0 ≤ (p:ℝ)^2-4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h.width_real 2]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht hp,
    mul_le_mul_of_nonneg_right h.credit (high_choose_pos (N-1) (s-1)),
    congrArg (fun y => y*highChoose (N-1) (s-1)) (load_eq hw p s)]

end Patterns.Weighted.AxisFlow
