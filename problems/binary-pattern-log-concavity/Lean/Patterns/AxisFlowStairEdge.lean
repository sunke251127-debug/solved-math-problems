import Patterns.AxisFlowStairRoll

/-!
# A moving sum with a fractional first term

Adding a first weight between zero and one preserves
the ratio order. In the adjacent minor the common
middle sum cancels exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def withEdge (p : ℕ) (e : ℝ) (f : ℕ → ℝ) (a : ℕ) := e*f a+roll p f a

theorem Stair.edge (hf : Stair f) (p : ℕ) (he : 0 ≤ e) (hu : e ≤ 1) :
    Stair (withEdge p e f) := by
  apply stair_local
  · intro a
    exact add_nonneg (mul_nonneg he (hf.nn a)) (sum_nonneg fun _ _ => hf.nn _)
  · intro a
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.down a) he) (hf.roll_down _ _)
  intro a
  have ht := mul_le_mul_of_nonneg_left (hf.cross (Nat.le_succ a)) (sq_nonneg e)
  have hh := mul_le_mul_of_nonneg_left (hf.roll_left (by omega : a ≤ a+1+1) p) he
  have hl := mul_le_mul_of_nonneg_left (hf.roll_left (le_refl (a+1)) p) (sub_nonneg.mpr hu)
  have hr := hf.roll_right (show a+p ≤ a+p+1 from Nat.le_succ _)
  have hb : roll p f a*withEdge p e f (a+1+1) ≤ roll p f (a+1)*withEdge p e f (a+1) := by
    unfold withEdge
    rw [roll_next p (a+1),show a+1+p+1=a+p+1+1 by omega]
    linarith only [hr,hl,congrArg (fun x : ℝ => roll p f (a+1)*x) (roll_next p a f)]
  unfold withEdge at hb ⊢
  linarith only [ht,hh,hb]

theorem Stair.full_roll (hf : Stair f) (p : ℕ) : Stair (roll p f) := by
  have ht : withEdge p 0 f = roll p f := by
    funext a
    simp [withEdge]
  rw [← ht]
  exact hf.edge p le_rfl zero_le_one

end Patterns.Weighted.AxisFlow
