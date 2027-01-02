import Patterns.AxisFlowDilation
import Patterns.LongPatternBinomial

/-!
# Ratios along the offset axis

The order of all shifted ratios follows from adjacent
pairs even with trailing zeros. The binomial case uses
the exact length difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

structure Stair (f : ℕ → ℝ) : Prop where
  nn : ∀ a, 0 ≤ f a
  down : ∀ a, f (a+1) ≤ f a
  cross : ∀ {a b : ℕ}, a ≤ b → f a*f (b+1) ≤ f (a+1)*f b

theorem stair_local (hf : ∀ a, 0 ≤ f a) (hm : ∀ a, f (a+1) ≤ f a)
    (hl : ∀ a, f a*f (a+1+1) ≤ f (a+1)*f (a+1)) : Stair f := by
  refine ⟨hf,hm,?_⟩
  intro a b hab
  induction b,hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b _ ih =>
    rcases (hf b).eq_or_lt with hb|hb
    · have h₁ := (hm (b+1)).trans ((hm b).trans hb.ge)
      exact (mul_nonpos_of_nonneg_of_nonpos (hf a) h₁).trans (mul_nonneg (hf _) (hf _))
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_right ih (hf (b+1)),
      mul_le_mul_of_nonneg_left (hl b) (hf a)]

theorem stair_binomial (n s : ℕ) : Stair (shifted n s) := by
  refine ⟨LongPattern.shift_nonnegative _ _,
    fun _ => LongPattern.shift_anti _ _ (Nat.le_succ _),?_⟩
  intro a b hab
  rcases lt_or_ge b n with hn|hn
  · have ha := dilate_base n s a
    have hb := dilate_base n s b
    unfold dilation at ha hb
    rw [Nat.cast_zero,sub_zero] at ha hb
    have he : (a:ℝ) ≤ b := by exact_mod_cast hab
    have ht : (b:ℝ) < n := by exact_mod_cast hn
    have hf := LongPattern.shift_nonnegative n s b
    have hh := sub_nonneg.mpr (LongPattern.shift_anti n s (Nat.le_succ a))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    linarith only [congrArg (fun x : ℝ => x*shifted n s b) ha,
      congrArg (fun x : ℝ => x*shifted n s a) hb,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hh) hf]
  have he : shifted n s (b+1) = 0 := by rw [shifted,if_neg (by omega)]
  rw [he,mul_zero]
  exact mul_nonneg (LongPattern.shift_nonnegative _ _ _) (LongPattern.shift_nonnegative _ _ _)

end Patterns.Weighted.AxisFlow
