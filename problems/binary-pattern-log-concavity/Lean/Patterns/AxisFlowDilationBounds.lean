import Patterns.AxisFlowDilationReserve

/-!
# Two nonnegative reserves

Adding one letter covers the optional leading step.
Without that letter the free binomial degree still fits
after subtracting the lengths of all double steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem paid_mix (he : 0 ≤ y) (p n s r a : ℕ) (hz : 0 ≤ z) :
    ((p:ℝ)-2)*z*mix marked y p n s r a z ≤
      ((n:ℝ)-a-s-r+1)*mix main y p n s r a z ∧
    (p:ℝ)*z*mix marked y p n s r a z ≤ ((n:ℝ)-a-s)*mix main y p n s r a z := by
  have ht : ((p:ℝ)-2)*z*mix marked y p n s r a z ≤
      ((n:ℝ)-a-s-r)*mix main y p n s r a z + front main y p n s r a z := by
    cases r with
    | zero =>
      have hh := slack_nonneg p n s 0 a hz
      rw [mix_zero,mix_zero,front,if_pos rfl,add_zero]
      exact sub_nonneg.mp hh
    | succ r =>
      have hh := slack_nonneg p n s (r+1) a hz
      have hb := mul_nonneg he (slack_nonneg p n s r a hz)
      simp only [mix_succ,front,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      unfold slack at hh hb
      rw [Nat.cast_succ] at hh ⊢
      linarith only [hh,hb]
  constructor
  · have hf : front main y p n s r a z ≤ mix main y p n s r a z :=
      le_add_of_nonneg_left (main_nn _ _ _ _ _ hz)
    linarith only [hf,ht]
  have hs : 0 ≤ mix singles y p n s r a z := by
    apply add_nonneg (singles_nn _ _ _ _ _ hz)
    unfold front
    split
    · exact le_rfl
    exact mul_nonneg he (singles_nn _ _ _ _ _ hz)
  rw [corrected] at hs
  linarith only [ht,hs]

end Patterns.Weighted.AxisFlow
