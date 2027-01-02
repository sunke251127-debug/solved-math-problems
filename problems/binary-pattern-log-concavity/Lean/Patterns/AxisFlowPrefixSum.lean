import Patterns.AxisFlowBoxes

/-!
# Partial sums and one bounded coordinate

Adding a free coordinate gives a prefix sum.
Capping that coordinate removes the prefix ending p
steps earlier. Both identities include offset zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

def reservoir : Coeffs := fun _ => 1

theorem prefix_eval (f : Coeffs) (t : ℕ) :
    (reservoir ⊛ f) t = ∑ i ∈ range (t+1), f i := by
  rw [Length.comm]
  simp [convolve,reservoir]

theorem gate_eval (f : Coeffs) (p t : ℕ) :
    (gate p ⊛ f) t = ∑ i ∈ range p, if i ≤ t then f (t-i) else 0 := by
  simp only [convolve,gate,ite_mul,one_mul,zero_mul,← sum_filter]
  have he : {i ∈ range (t+1) | i < p} = {i ∈ range p | i ≤ t} := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

theorem gate_eq (f : Coeffs) (p t : ℕ) :
    (gate p ⊛ f) t = (reservoir ⊛ f) t -
      if p ≤ t then (reservoir ⊛ f) (t-p) else 0 := by
  by_cases h : p ≤ t
  · rw [if_pos h,eq_sub_iff_add_eq,gate_eval]
    have he : t+1 = p+(t-p+1) := by omega
    conv_rhs =>
      rw [convolve,he,sum_range_add]
    simp only [reservoir,one_mul]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i hi => if_pos (by have := mem_range.mp hi; omega)
    · simp only [convolve,reservoir,one_mul,Nat.sub_sub]
  rw [if_neg h,sub_zero,convolve,convolve]
  apply sum_congr rfl
  intro i hi
  rw [gate,if_pos (by have := mem_range.mp hi; omega)]
  rfl

theorem boxes_sum (p s q : ℕ) :
    boxes p (s+1) q = reservoir ⊛ boxes p s q := by
  induction q with
  | zero =>
    funext t
    rw [prefix_eval]
    induction t with
    | zero => simp [boxes]
    | succ t ih =>
      rw [sum_range_succ,← ih]
      simp only [boxes,show s+1+(t+1)=s+1+t+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
        show s+(t+1)=s+1+t by omega]
      ring
  | succ q ih => rw [boxes,ih,boxes,Length.swap]

theorem boxes_cut (p s q t : ℕ) :
    boxes p s (q+1) t = boxes p (s+1) q t - if p ≤ t then boxes p (s+1) q (t-p) else 0 := by
  rw [boxes,gate_eq,boxes_sum]

end Patterns.Weighted.AxisFlow
