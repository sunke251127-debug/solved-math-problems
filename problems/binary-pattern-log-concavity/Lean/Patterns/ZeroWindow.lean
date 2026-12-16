import Patterns.WeightedThreeAll

/-! The flat zero-weight limit has moving extremizers. The two neighboring
binomial windows have a common elementary ratio estimate. -/

noncomputable section
namespace Patterns.Weighted.Avoid

structure Fits (s e A B C : ℝ) : Prop where
  left : 0 ≤ A
  mid : 0 ≤ B
  right : 0 ≤ C
  loL : s*(s+e)*B ≤ (e+1)*(e+2)*A
  hiL : e*(e+1)*A ≤ s*(s+e+1)*B
  loR : (e-1)*(e-2)*B ≤ (s+e)*(s+1)*C
  hiR : (s+e)*(s+1)*C ≤ e*(e-1)*B

theorem Fits.add {s e A B C a b c : ℝ} (h : Fits s e A B C) (g : Fits s e a b c) :
    Fits s e (A+a) (B+b) (C+c) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  rcases g with ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩
  constructor <;> linarith

private theorem left_id (t s : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (t+1:ℝ)*s*(t.choose s:ℝ) =
      ((t:ℝ)-s+1)*(t-s+2)*((t+1).choose (s-1):ℝ) := by
  have h₁ : (t+1:ℝ)*(t.choose s:ℝ) =
      ((t+1).choose s:ℝ)*((t:ℝ)-s+1) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq t s)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : s ≤ t+1)] at h
    push_cast at h
    linarith
  have h₂ : ((t+1).choose s:ℝ)*s = ((t+1).choose (s-1):ℝ)*((t:ℝ)-s+2) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (t+1) (s-1))
    rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : s-1 ≤ t+1),Nat.cast_sub hs] at h
    push_cast at h
    linarith
  linear_combination (s:ℝ)*h₁ + ((t:ℝ)-s+1)*h₂

private theorem right_id (t s : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (t:ℝ)*(s+1)*((t-1).choose (s+1):ℝ) =
      ((t:ℝ)-s)*(t-s-1)*(t.choose s:ℝ) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simp [Nat.choose_eq_zero_of_lt (show s-1<s+1 by omega)]
  have h₁ : (t.choose (s+1):ℝ)*(s+1) = (t.choose s:ℝ)*((t:ℝ)-s) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq t s)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht] at h
    simpa using h
  have h₂ : (t:ℝ)*((t-1).choose (s+1):ℝ) =
      (t.choose (s+1):ℝ)*((t:ℝ)-s-1) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq (t-1) (s+1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t),Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : s+1 ≤ t)] at h
    push_cast at h
    linarith
  linear_combination ((t:ℝ)-s-1)*h₁ + ((s:ℝ)+1)*h₂

theorem binomial (s e t : ℕ) (hs : 1 ≤ s) (he : 1 ≤ e) (ht : t=s+e ∨ t+1=s+e) :
    Fits s e ((t+1).choose (s-1)) (t.choose s) ((t-1).choose (s+1)) := by
  have ls := left_id t s hs (by omega)
  have rs := right_id t s hs (by omega)
  have A := Nat.cast_nonneg (α:=ℝ) ((t+1).choose (s-1))
  have B := Nat.cast_nonneg (α:=ℝ) (t.choose s)
  have C := Nat.cast_nonneg (α:=ℝ) ((t-1).choose (s+1))
  have hr : (1:ℝ) ≤ e := by exact_mod_cast he
  have tcase : (t:ℝ)=s+e ∨ (t:ℝ)=(s:ℝ)+e-1 := by
    rcases ht with h|h
    · left; exact_mod_cast h
    · right; linarith only [show (t:ℝ)+1=s+e by exact_mod_cast h]
  have hA := mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) A
  have hB := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) B
  have hC := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) C
  have hD := mul_nonneg (sub_nonneg.mpr hr) B
  rcases tcase with h|h <;> rw [h] at ls rs <;> refine ⟨A,B,C,?_,?_,?_,?_⟩
  all_goals try linarith only [ls,rs,A,B,C,hA,hB,hC,hD]
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hv : ((s:ℝ)+1)*((t-1).choose (s+1):ℝ) ≤ ((e:ℝ)-1)*(t.choose s:ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (s:ℝ)+e-1)
    nlinarith only [rs,mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity) hD]
  linarith only [rs,hv,hD]

end Patterns.Weighted.Avoid
