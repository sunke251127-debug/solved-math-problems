import Patterns.AxisFlowStairDrop

/-!
# A linear decay estimate across many steps

Sum the single-step losses. Each contributes at
least the final value divided by the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem Paced.span (hf : Paced p f) (h : a ≤ b) :
    ((p:ℝ)+(b:ℝ)-a)*f b ≤ p*f a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hab : (a:ℝ) ≤ b := by exact_mod_cast h
    push_cast
    linarith only [ih,hf.pace b,
      mul_le_mul_of_nonneg_left (hf.down b) (sub_nonneg.mpr hab)]

theorem Paced.before (hf : Paced p f) (h : a ≤ b) :
    (2*(p:ℝ)+b-a)*f b ≤ 2*p*f a := by
  have hab : (a:ℝ) ≤ b := by exact_mod_cast h
  linarith only [hf.span h,mul_nonneg (sub_nonneg.mpr hab) (hf.nn b)]

theorem Paced.after (hf : Paced p f) (h : a ≤ b) (hu : b ≤ a+p) :
    2*(p:ℝ)*f b ≤ (2*(p:ℝ)+a-b)*f a := by
  have hab : (a:ℝ) ≤ b := by exact_mod_cast h
  have ha : (b:ℝ) ≤ (a:ℝ)+p := by exact_mod_cast hu
  have ht : 0 ≤ (2*(p:ℝ)+a-b) := by linarith only [ha,hab]
  have he := hf.span h
  rcases (Nat.cast_nonneg (α:=ℝ) p).eq_or_lt with hp|hp
  · linarith only [hp,congrArg (fun x : ℝ => 2*x*f b) hp,mul_nonneg ht (hf.nn a)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he ht,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)) (hf.nn b)]

end Patterns.Weighted.AxisFlow
