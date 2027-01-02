import Patterns.AxisFlowSpeedBase

/-!
# The increase of the budget under one or two slots

An ordinary step is controlled by the affine inequality
for a decreasing convex sequence. The full shift of a
double step pays the two linear costs exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem budget_walk (p n r a : ℕ) (hs : 2 ≤ s) (hz : 0 ≤ z)
    (h : ∀ b, 0 ≤ budgetAt p n s r b (main p n s r b z) (main p n s r (b+1) z)) :
    0 ≤ budgetAt p n s (r+1) a (∑ j ∈ range p, main p n s r (a+j+1) z)
      (∑ j ∈ range p, main p n s r (a+1+j+1) z) := by
  let f := fun j => main p n s r (a+j+1) z
  have he (j : ℕ) : f (j+1) = main p n s r (a+j+1+1) z := by
    dsimp [f]
    rw [show a+(j+1)+1=a+j+1+1 by omega]
  have hm : f (p+1) ≤ f p := by
    rw [he]
    exact main_decreases _ _ _ _ (by omega) hz
  have hc (j : ℕ) : f (j+1)-f (j+2) ≤ f j-f (j+1) := by
    rw [he,he (j+1),show a+(j+1)+1=a+j+1+1 by omega]
    exact main_convex _ _ _ _ hs hz
  have ht := walk_average p f (main_nn _ _ _ _ _ hz) hm hc
  have hu := sum_nonneg (s:=range p) fun j _ =>
    show 0 ≤ budgetAt p n s r (a+j+1) (f j) (f (j+1)) by rw [he]; exact h _
  have hl := sub_nonneg.mpr (ht.trans hu)
  have h₁ (j : ℕ) : a+1+j+1=a+(j+1)+1 := by omega
  simp only [h₁]
  change 0 ≤ budgetAt p n s (r+1) a (∑ j ∈ range p, f j) (∑ j ∈ range p, f (j+1))
  unfold budgetAt
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  rw [← sum_sub_distrib] at hl
  apply le_trans hl
  apply sum_le_sum
  intro j _
  unfold budgetAt
  push_cast
  exact le_of_eq (by ring)

theorem budget_pair (p n s r a : ℕ)
    (h : 0 ≤ budgetAt p n s r (a+p) x y) (hm : y ≤ x) :
    0 ≤ budgetAt p n s (r+2) a x y := by
  unfold budgetAt at h ⊢
  push_cast at h ⊢
  linarith only [h,mul_nonneg (sq_nonneg (p:ℝ)) (sub_nonneg.mpr hm)]

end Patterns.Weighted.AxisFlow
