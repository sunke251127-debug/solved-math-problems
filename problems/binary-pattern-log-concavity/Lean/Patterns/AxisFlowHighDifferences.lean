import Patterns.AxisFlowHighCubic

/-!
# Signs of the binomial remainders

To the right all three remainders are nonnegative.
To the left only the first difference changes
the direction of the inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_forward (n s k : ℕ) :
    0 ≤ highError n s (n+k) ∧ 0 ≤ highFirst n s (n+k) ∧ 0 ≤ highSecond n s (n+k) := by
  induction k with
  | zero => simp [highError,highCubic,highFirst,highSecond]
  | succ k ih =>
    obtain ⟨ha,hb,hc⟩ := high_steps n s (n+k)
    have hd : highChoose n s ≤ highChoose (n+k+1) s :=
      Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    change 0 ≤ highError n s (n+k+1) ∧ 0 ≤ highFirst n s (n+k+1) ∧ 0 ≤ highSecond n s (n+k+1)
    rcases ih with ⟨he,hf,hg⟩
    exact ⟨by linarith only [ha,hb,hc,hd,he,hf,hg],by linarith only [hb,hc,hd,hf,hg],
      by linarith only [hc,hd,hg]⟩

theorem high_backward (n s k : ℕ) (hk : k ≤ n) :
    0 ≤ highError n s (n-k) ∧ highFirst n s (n-k) ≤ 0 ∧ 0 ≤ highSecond n s (n-k) := by
  induction k with
  | zero => simp [highError,highCubic,highFirst,highSecond]
  | succ k ih =>
    have hh := high_steps n s (n-(k+1))
    rw [show n-(k+1)+1=n-k by omega] at hh
    obtain ⟨ha,hb,hc⟩ := hh
    have hd : highChoose (n-k) s ≤ highChoose n s :=
      Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le _ _))
    obtain ⟨he,hf,hg⟩ := ih (by omega)
    exact ⟨by linarith only [ha,he,hf],by linarith only [hb,hf,hg],
      by linarith only [hc,hd,hg]⟩

theorem high_cubic (n s i : ℕ) :
    highCubic (highChoose (n+3) (s+3)) (highChoose (n+2) (s+2))
      (highChoose (n+1) (s+1)) (highChoose n s) ((n:ℝ)-i) ≤ highChoose (i+3) (s+3) := by
  apply sub_nonneg.mp
  change 0 ≤ highError n s i
  rcases le_total n i with h|h
  · have hh := (high_forward n s (i-n)).1
    rwa [Nat.add_sub_of_le h] at hh
  have hh := (high_backward n s (n-i) (by omega)).1
  rwa [show n-(n-i)=i by omega] at hh

end Patterns.Weighted.AxisFlow
