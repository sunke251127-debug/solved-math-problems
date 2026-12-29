import Patterns.AxisFlowHighMoment

/-!
# The two-step moment inequality

The odd case follows by dropping a nonnegative
quantity. In the even case the bound on r times
the single-step mass absorbs the extra term for r at least 600000.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_limit_mul (hr : 0 < (r:ℝ)) (i : ℕ) :
    highLimit r i*r = 30000000000*(i:ℝ)+(if i%2=1 then (300000:ℝ) else 0)*r := by
  rw [highLimit,add_mul,div_mul_cancel₀ _ hr.ne']

theorem high_mix (hr : 0 < (r:ℝ)) (hr' : 600000 ≤ (r:ℝ)) (hw : 0 ≤ W) (hy : 0 ≤ Y)
    (he : i%2=0 → (r:ℝ)*W ≤ 100000*(W+Y)) :
    (highLimit r (i+1)+250000)*W+highLimit r i*Y ≤ highLimit r (i+2)*(W+Y) := by
  have h₀ := high_limit_mul hr i
  have h₁ := high_limit_mul hr (i+1)
  have h₂ := high_limit_mul hr (i+2)
  apply le_of_mul_le_mul_right _ hr
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi
  · rw [if_neg (by omega : i%2≠1)] at h₀
    rw [if_pos (by omega : (i+1)%2=1),Nat.cast_succ] at h₁
    rw [if_neg (by omega : (i+2)%2≠1),Nat.cast_add,Nat.cast_ofNat] at h₂
    linarith only [congrArg (fun a => a*W) h₁,congrArg (fun a => a*Y) h₀,
      congrArg (fun a => a*(W+Y)) h₂,he hi,mul_le_mul_of_nonneg_right hr' hw]
  rw [if_pos hi] at h₀
  rw [if_neg (by omega : (i+1)%2≠1),Nat.cast_succ] at h₁
  rw [if_pos (by omega : (i+2)%2=1),Nat.cast_add,Nat.cast_ofNat] at h₂
  linarith only [congrArg (fun a => a*W) h₁,congrArg (fun a => a*Y) h₀,
    congrArg (fun a => a*(W+Y)) h₂,mul_nonneg hr.le hw,hw,hy]

theorem high_around_add (f g : ℕ → ℝ) (h : ℕ) (x : ℝ) :
    around (f+g) h x=around f h x+around g h x := by
  simp only [around,firstMoment,Pi.add_apply]
  ring

end Patterns.Weighted.AxisFlow
