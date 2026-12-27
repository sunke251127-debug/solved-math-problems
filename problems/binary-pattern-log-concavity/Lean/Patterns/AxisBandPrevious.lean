import Patterns.DimerSignLeading

/-!
# Two highest coefficients for a three-bit pattern

At an odd tiling length 2b+1 the penultimate middle
coefficient is at least b/12 of the leading coefficient.
The same comparison works for both possible boundary terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open DimerSign

theorem penultimate {l : ℤ} (hl : 0 ≤ l) :
    W (2*l+1) (l-1) = ((l:ℝ)+1)*l*(l+2)/6 := by
  have h := W_step (2*l+1) (l-1)
  rw [sub_add_cancel,last_odd hl] at h
  push_cast at h
  linarith only [h]

theorem previous_length (s : ℕ) {w : ℤ} (hw : 1 ≤ w) :
    D s w ≤ ((s:ℝ)+1)*D s (w-1) := by
  have h := ahead s (show 0 ≤ w-1 by omega)
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel] at h
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  rw [h,mul_comm ((s:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ (D_nonneg _ _)
  rw [div_le_iff₀ (zero_lt_one.trans_le hw')]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr hw')]

private theorem previous_factor {a b M N : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hn : 0 ≤ N) (h : M ≤ (2*b+3)*N) :
    b * (a*M) ≤ 12*(a*b*(b+2)/6*N) := by
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg hb ha)
  linarith only [ht,mul_nonneg (mul_nonneg hb ha) hn]

theorem previous_block {l w N : ℤ} {s : ℕ} {e : ℝ} (hl : 0 ≤ l) (he : 0 ≤ e)
    (hs : (s:ℤ) ≤ 2*l+2) (hw : 1 ≤ w) (h : w=N-s-l-1) :
    (l:ℝ)*DimerSign.block N s (2*l+1) e l ≤ 12*DimerSign.block N s (2*l+1) e (l-1) := by
  have hb : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have ht : (s:ℝ) ≤ 2*l+2 := by exact_mod_cast hs
  have hd (t : ℤ) (hh : 1 ≤ t) : D s t ≤ (2*(l:ℝ)+3)*D s (t-1) :=
    (previous_length s hh).trans (mul_le_mul_of_nonneg_right (by linarith) (D_nonneg _ _))
  have h₁ := previous_factor hb (show 0 ≤ (l:ℝ)+1 by positivity)
    (D_nonneg _ _) (hd w hw)
  have h₂ := previous_factor hb (show 0 ≤ (1:ℝ) by norm_num)
    (D_nonneg _ _) (hd (w+1) (by omega))
  rw [add_sub_cancel_right,one_mul,one_mul] at h₂
  have h₃ : (l:ℝ)*D s (w+1) ≤ 12*((l:ℝ)*(l+1)/2 * D s w) := by
    linarith only [h₂,mul_nonneg (mul_nonneg hb hb) (D_nonneg s w),
      mul_nonneg hb (D_nonneg s w)]
  rw [middle_odd hl h,DimerSign.block,add_sub_cancel_right,DimerSign.coef,DimerSign.coef,penultimate hl,
    previous_even hl,show N-s-(2*l+1)+(l-1)=w-1 by omega,
    show N-s-2*l+(l-1)=w by omega]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ he]

theorem previous_mid {p : Frame} {b : ℕ} (hr : p.r=2*b+1) :
    (b:ℝ)*p.mid b ≤ 12*p.mid ((b:ℤ)-1) := by
  have hk := p.row.1
  have hs := p.degree.2
  have ht := previous_block (l:=(b:ℤ)) (s:=p.s+1) (e:=(p.e:ℝ)) (by omega)
    (by positivity) (by omega) p.slack_pos (Frame.odd_slack hr)
  rw [Int.cast_natCast,show 2*(b:ℤ)+1=(p.r:ℤ) by omega] at ht
  exact ht

end Patterns.Weighted.AxisBand
