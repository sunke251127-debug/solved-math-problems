import Patterns.AxisFlowTiltMoments
import Patterns.AxisFlowTwinBoost

/-!
# Binomial comparisons across the end of the support

At order zero the shifted kernel is an indicator.
At positive orders the Pascal identity crosses the
end of the support without an additional term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_nn (m : Model Z) (p n a s : ℕ) : 0 ≤ tier m p n 0 a s := by
  simp only [tier,row,shifted]
  split <;> positivity

theorem base_step (m : Model Z) (p n a s : ℕ) :
    tier m p n 0 a (s+1) = tier m p n 0 (a+1) (s+1) + tier m p n 0 (a+1) s := by
  by_cases ha : a+1 ≤ n
  · exact tier_pascal m p n 0 a s ha
  simp only [tier,row,shifted,if_neg ha,add_zero]
  split
  · rw [show n-a=0 by omega,Nat.choose_eq_zero_of_lt (by omega : 0 < s+1),Nat.cast_zero]
  · rfl

theorem base_mono (m : Model Z) (p n s : ℕ) (hab : a ≤ b) :
    tier m p n 0 b s ≤ tier m p n 0 a s := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    apply le_trans _ ih
    cases s with
    | zero =>
      by_cases h : b+1 ≤ n
      · rw [tier_zero m p n _ _ h,tier_zero m p n b _ (by omega)]
        simp
      simp only [tier,row,shifted,if_neg h]
      split <;> positivity
    | succ s =>
      rw [base_step m p n b s]
      exact le_add_of_nonneg_right (base_nn m p n _ _)

theorem base_first (m : Model Z) (p n a s : ℕ) :
    ((s:ℝ)+1)*tier m p n 0 a (s+1) = ((n:ℝ)-a-s)*tier m p n 0 a s :=
  shifted_first n s a

theorem base_balance (m : Model Z) (p n : ℕ) (hs : 1 ≤ s) (hab : a+d ≤ b) :
    tier m p n 0 (a+d) s + tier m p n 0 b s ≤
      tier m p n 0 a s + tier m p n 0 (b+d) s ∧
    tier m p n 0 a s * tier m p n 0 (b+d) s ≤
      tier m p n 0 (a+d) s * tier m p n 0 b s := by
  obtain ⟨s,rfl⟩ : ∃ k, s=k+1 := ⟨s-1,by omega⟩
  induction d generalizing a with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    have hh := ih (a:=a+1) (by omega)
    rw [show a+(d+1)=a+1+d by omega,show b+(d+1)=b+d+1 by omega]
    have he := base_step m p n a s
    have ht := base_step m p n (b+d) s
    have hu := base_mono m p n s (by omega : a+1 ≤ b+d+1)
    constructor
    · linarith only [hh.1,he,ht,hu]
    apply le_trans _ hh.2
    rw [he,ht]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s+1 by positivity)
    have hl : ((n:ℝ)-(b+d+1:ℕ)-s) ≤ (n:ℝ)-(a+1:ℕ)-s :=
      by
        have h : ((a+1:ℕ):ℝ) ≤ (b+d+1:ℕ) := Nat.cast_le.mpr (by omega)
        linarith only [h]
    have hv := mul_le_mul_of_nonneg_right hl
      (mul_nonneg (base_nn m p n (a+1) s) (base_nn m p n (b+d+1) s))
    linear_combination hv + tier m p n 0 (a+1) s * base_first m p n (b+d+1) s
      - tier m p n 0 (b+d+1) s * base_first m p n (a+1) s

end Patterns.Weighted.AxisFlow
