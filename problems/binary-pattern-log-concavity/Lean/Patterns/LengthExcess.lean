import Patterns.LengthRise

/-! The final admissible integer slope is +1. This is equivalent
to log-concavity of rising-binomial-normalized convolution powers
of a log-concave sequence on the nonnegative integers. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {n s : ℕ}

theorem Kernel.rising_cross (hm : Kernel m) (hs : 1 ≤ s) (n : ℕ) :
    ((s:ℝ)+1)*n*parts m s n*parts m (s+2) (n+2) ≤
      (s:ℝ)*(n+1)*parts m (s+1) (n+1)^2 := by
  let f := parts m s
  let b := parts m (s+1)
  have h₁ : (advance m ⊛ advance b) n * moment f n ≤
      b (n+1) * (advance m ⊛ moment f) n := by
    unfold convolve
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hu := hm.rise_power hs (n-i) n (by omega)
    change moment f n * advance b (n-i) ≤ moment f (n-i) * b (n+1) at hu
    have hp : 0 ≤ advance m i := hm.nn _
    linarith only [mul_le_mul_of_nonneg_left hu hp]
  rw [comm (advance m),← advance_product (hm.factors (s+1) (by omega)).reg.zero,
    comm b,← advance_product hm.zero,← advance_product hm.zero] at h₁
  have h₂ := (hm.factors s hs).mean (n+1)
  have h₃ := congrFun (moment_product m f) (n+1)
  have h₄ := (hm.factors (s+1) (by omega)).reg.nn (n+1)
  change parts m (s+2) (n+2)*moment f n ≤ b (n+1)*(m ⊛ moment f) (n+1) at h₁
  change (m ⊛ moment f) (n+1) ≤ (s:ℝ)*(moment m ⊛ f) (n+1) at h₂
  change moment b (n+1) = (moment m ⊛ f) (n+1) + (m ⊛ moment f) (n+1) at h₃
  change 0 ≤ b (n+1) at h₄
  change ((s:ℝ)+1)*n*f n*parts m (s+2) (n+2) ≤ (s:ℝ)*(n+1)*b (n+1)^2
  rw [moment] at h₁
  rw [moment,Nat.cast_add,Nat.cast_one] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h₂ h₄,congrArg (· * (s:ℝ)*b (n+1)) h₃]

theorem choose_step (hs : 1 ≤ s) (hn : s ≤ n) :
    (n:ℝ)*((n-1).choose (s-1):ℝ) = (n.choose s:ℝ)*s := by
  have h := Nat.add_one_mul_choose_eq (n-1) (s-1)
  rw [Nat.sub_add_cancel hs,Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact_mod_cast h

theorem Kernel.fixed_excess (hm : Kernel m) (hs : 1 ≤ s) (hn : s ≤ n) :
    normalized m n s * normalized m (n+2) (s+2) ≤ normalized m (n+1) (s+1)^2 := by
  have hu := hm.rising_cross hs n
  rw [parts_scale m hs hn,parts_scale m (by omega : 1 ≤ s+1) (by omega),
    parts_scale m (by omega : 1 ≤ s+2) (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,
    show n+2-1=n+1 by omega,show s+2-1=s+1 by omega] at hu
  have h₁ := choose_step hs hn
  have h₂ := choose_step (by omega : 1 ≤ s+1) (by omega : s+1 ≤ n+1)
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_add,Nat.cast_one] at h₂
  have h₃ : 0 < (s:ℝ) := by exact_mod_cast hs
  have h₄ : 0 < (n.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*(n+1)*(n.choose s:ℝ)^2 by positivity)
  let v := normalized m n s * normalized m (n+2) (s+2)
  have he := congrArg (· * ((s:ℝ)+1)*((n+1).choose (s+1):ℝ) * v) h₁
  have he' := congrArg (· * (s:ℝ)*(n.choose s:ℝ) * v) h₂
  unfold v at he he'
  linarith only [hu,he,he']

end Patterns.Length
