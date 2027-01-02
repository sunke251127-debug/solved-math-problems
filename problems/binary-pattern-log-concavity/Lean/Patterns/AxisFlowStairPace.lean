import Patterns.AxisFlowStairEdge

/-!
# A lower bound on the decay per step

On lengths at most the order times the width, the
binomial loses at least one part in p+1 per step.
The same bound holds after summing translates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

structure Paced (p : ℕ) (f : ℕ → ℝ) : Prop extends Stair f where
  pace : ∀ a, ((p:ℝ)+1)*f (a+1) ≤ p*f a

theorem paced_binomial (hs : 1 ≤ s) (hn : n ≤ s*p) :
    Paced p (shifted n s) := by
  refine ⟨stair_binomial _ _,?_⟩
  intro a
  have he := dilate_base n s a
  unfold dilation at he
  rw [Nat.cast_zero,sub_zero] at he
  have hu : (n:ℝ) ≤ s*p := by exact_mod_cast hn
  have ht : 0 < (s:ℝ) := by exact_mod_cast hs
  have ha : 0 ≤ (a:ℝ) := by positivity
  have hd := sub_nonneg.mpr (LongPattern.shift_anti n s (Nat.le_succ a))
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,mul_nonneg (sub_nonneg.mpr (show (n:ℝ)-a ≤ s*p by linarith only [hu,ha])) hd,
    mul_nonneg ht.le hd]

theorem Paced.shift (hf : Paced p f) : Paced p (fun a => f (a+1)) := by
  refine ⟨⟨fun _ => hf.nn _,fun _ => hf.down _,?_⟩,fun _ => hf.pace _⟩
  intro a b hab
  exact hf.cross (Nat.succ_le_succ hab)

theorem Paced.sum_bound (hf : Paced p f) (a : ℕ) :
    ((p:ℝ)+1)*roll p f (a+1) ≤ p*roll p f a := by
  unfold roll
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [show a+1+i+1=a+i+1+1 by omega]
  exact hf.pace _

theorem Paced.full (hf : Paced p f) : Paced p (roll p f) :=
  ⟨hf.toStair.full_roll p,hf.sum_bound⟩

theorem Paced.border (hf : Paced p f) (he : 0 ≤ e) (hu : e ≤ 1) :
    Paced p (withEdge p e f) := by
  refine ⟨hf.toStair.edge p he hu,?_⟩
  intro a
  unfold withEdge
  linarith only [mul_le_mul_of_nonneg_left (hf.pace a) he,hf.sum_bound a]

end Patterns.Weighted.AxisFlow
