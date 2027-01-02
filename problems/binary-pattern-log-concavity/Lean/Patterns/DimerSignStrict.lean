import Patterns.DimerSignPositive

/-!
# Strictness one degree below an odd top

At this degree the unweighted product on the outer pair is
supported at just two possible left indices. Both give a
nonnegative drop. The rightmost gives a positive drop when the
right neighbor fits. No asymptotic estimate is used.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {l N : ℤ} {e : ℝ}

theorem concentrated (s : ℕ) (p c i : ℤ) (hi : c ≤ 2*i+1) :
    0 ≤ dropAt s p c i := by
  apply sub_nonneg.mpr
  exact endpoint _ (by omega) (by omega) (by omega)

theorem strict_drop (s : ℕ) (p c i : ℤ) (hi : c ≤ 2*i+1)
    (ha : 0 ≤ p+i) (hb : 0 ≤ p+c-i) : 0 < dropAt s p c i := by
  apply sub_pos.mpr
  exact H_strict _ (by omega) (by omega) (by omega) (mul_pos (D_pos _ ha) (D_pos _ hb))

theorem one_pair (N l i : ℤ) (s : ℕ) :
    coef N (s+1) (2*l) i * coef N (s+1) (2*l+2) (2*l-i) -
      coef N s (2*l) i * coef N (s+2) (2*l+2) (2*l-i) =
      (W (2*l) i * W (2*l+2) (2*l-i)) *
        dropAt (s+1) (N-(s+1:ℕ)-2*l) (2*l-2) i := by
  let p := N-(s+1:ℕ)-2*l
  have he := telescope s (p+i) (p+(2*l-2)-i)
  rw [show p+i+1=p+(i+1) by omega,
    show p+(2*l-2)-i-1=p+(2*l-2)-(i+1) by omega] at he
  unfold coef dropAt
  rw [← he,show p+(2*l-2)-i=N-(s+1:ℕ)-(2*l+2)+(2*l-i) by unfold p; omega,
    show p+(i+1)=N-s-2*l+i by unfold p; omega,
    show p+(2*l-2)-(i+1)=N-(s+2:ℕ)-(2*l+2)+(2*l-i) by unfold p; omega]
  unfold p
  ring

theorem strict_move (s : ℕ) (hl : 0 ≤ l) (hw : (s:ℤ)+l+3 ≤ N) :
    convolve (2*l) (coef N s (2*l)) (coef N (s+2) (2*l+2)) <
      convolve (2*l) (coef N (s+1) (2*l)) (coef N (s+1) (2*l+2)) := by
  rw [← sub_pos,convolve,convolve,← sum_sub_distrib]
  simp only [one_pair]
  apply sum_pos'
  · intro i _
    rcases lt_or_ge (2*l+2) (2*(2*l-i)) with h|h
    · rw [W_out (.inr h),mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (W_nonneg _ _) (W_nonneg _ _))
      (concentrated _ _ _ _ (by omega))
  refine ⟨l,mem_Icc.mpr ⟨hl,by omega⟩,?_⟩
  exact mul_pos (mul_pos (W_pos hl le_rfl) (W_pos (by omega) (by omega)))
    (strict_drop _ _ _ _ (by omega) (by omega) (by omega))

theorem odd_strict (b : ℕ) (he : 0 ≤ e) (s : ℕ)
    (hw : (s:ℤ)+b+3 ≤ N) : 0 < detAt N s (2*(b:ℤ)+1) e (2*(b:ℤ)) := by
  apply lt_of_lt_of_le _ (penultimate b he N s)
  unfold part
  apply sub_pos.mpr
  have ht := lower (show (0:ℤ) ≤ 2*(b:ℤ)+1 by omega) (Or.inl (rfl : (0:ℤ)=0))
    (show 2*(b:ℤ) < 2*b+1 by omega) N (s+1)
  simp only [add_zero,add_sub_cancel_right,show 2*(b:ℤ)+1+1=2*(b:ℤ)+2 by omega] at ht
  have hs := strict_move s (show (0:ℤ) ≤ b by omega) hw
  simp only [add_zero,add_sub_cancel_right,show 2*(b:ℤ)+1+1=2*(b:ℤ)+2 by omega]
  exact hs.trans_le ht

end Patterns.Weighted.DimerSign
