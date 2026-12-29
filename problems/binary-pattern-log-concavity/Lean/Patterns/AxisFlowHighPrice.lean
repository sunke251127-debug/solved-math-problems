import Patterns.AxisFlowHighCredit

/-!
# Paying for the remaining half step

The reference is at least the central value
minus half a first difference. Account for that
half step before using the lower bound on the
space left for the binomial coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_middle_price (p : ℕ) (hs : 1 ≤ s) (hN : 1 ≤ N) :
    ((N:ℝ)-(s:ℝ)/2)*highChoose (N-1) (s-1) ≤ (s:ℝ)*highMiddle p N s := by
  have hp : (↑(p%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show p%2 ≤ 1 by omega)
  rw [highMiddle]
  linarith only [high_difference hs hN,
    mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s)
      (high_choose_pos (N-1) (s-1)))]

theorem HighRange.mid_space (h : HighRange p n r s) (hn : n ≤ N+r*p) :
    (n:ℝ)-103/100*((p:ℝ)*s) ≤ (N:ℝ)-(s:ℝ)/2 := by
  have hh : (n:ℝ) ≤ N+(r:ℝ)*p := by exact_mod_cast hn
  have hr : (r:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast h.near
  have ht : (r:ℝ) ≤ 1001/1000*(s:ℝ) := by linarith only [hr,h.order_real]
  linarith only [hh,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_right h.width_real (Nat.cast_nonneg s),Nat.cast_nonneg (α:=ℝ) s]

theorem HighRange.price (h : HighRange p n r s) (hN : 3 ≤ N) (hn : n ≤ N+r*p) :
    (1-147/100*loadFactor p n s)*highChoose (N-1) (s-1) ≤
      2*highDebit p n s*highMiddle p N s := by
  have hs := h.s_pos
  have hw := h.positive
  have ht := (mul_le_mul_of_nonneg_right (h.mid_space hn)
    (high_choose_pos (N-1) (s-1))).trans
    (high_middle_price p (by omega : 1 ≤ s) (by omega))
  have ha := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1-11/25*loadFactor p n s by linarith only [h.load.2])
  have hh : 2*highDebit p n s*n=(s:ℝ)*(1-11/25*loadFactor p n s) := by
    rw [highDebit]
    field_simp <;> ring
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  linarith only [ha,congrArg (fun y => y*highMiddle p N s) hh,
    congrArg (fun y => y*highChoose (N-1) (s-1)) (load_eq hw p s),
    mul_nonneg (show 0 ≤ loadFactor p n s*((p:ℝ)*s) by have := h.load.1; positivity)
      (high_choose_pos (N-1) (s-1))]

end Patterns.Weighted.AxisFlow
