import Patterns.FourMass

/-! The exceptional delay distribution, translated to its minimum,
dominates the uniform distribution on the first three sites. This preserves
the favorable sign of the even Cassini correction without a loss term. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

open EdgePath.Law

def window (f : ℕ → ℝ) (j : ℕ) := f j+f (j+1)+f (j+2)

theorem window_anti {f : ℕ → ℝ} (hd : Antitone f) : Antitone (window f) :=
  fun _ _ h => add_le_add (add_le_add (hd h) (hd (Nat.add_le_add_right h _)))
    (hd (Nat.add_le_add_right h _))

theorem window_up (f : ℕ → ℝ) (j k : ℕ) : window (up f k) j=window f (j+k) := by
  simp only [window,up,show j+1+k=j+k+1 by omega,show j+2+k=j+k+2 by omega]

theorem window_bound (hw : w.e=true) {f : ℕ → ℝ} (hd : Antitone f) (j : ℕ) :
    3*w.value (j+1) f ≤ w.total (j+1)*window f j := by
  induction j using Nat.strong_induction_on generalizing f with
  | h j ih =>
    match j with
    | 0 =>
      norm_num [window,total_one,value_one,hw]
      linarith
    | 1 =>
      rw [w.value_step 0,w.total_step 0]
      norm_num [value_one,value_zero,hw,up,total_zero,total_one,window]
      linarith only [hd (show 3 ≤ 4 by norm_num),
        mul_le_mul_of_nonneg_left (hd (show 1 ≤ 2 by norm_num)) (add_nonneg (by norm_num : (0:ℝ) ≤ 3) w.hz),
        mul_le_mul_of_nonneg_left (hd (show 2 ≤ 3 by norm_num)) (show 0 ≤ 3-w.z by linarith [w.hz'])]
    | i+2 =>
      have hu (k : ℕ) : Antitone (up f k) := fun _ _ h => hd (Nat.add_le_add_right h k)
      have h1 := ih (i+1) (by omega) (hu 1)
      have h2 := ih (i+1) (by omega) (hu 2)
      have h3 := ih i (by omega) (hu 2)
      rw [window_up] at h1 h2 h3
      have h4 := mul_le_mul_of_nonneg_left
        (window_anti hd (by omega : i+2 ≤ i+1+2)) (w.total_nn (i+2))
      rw [w.value_step (i+1),w.total_step (i+1)]
      linarith only [h1,h2,h4,mul_le_mul_of_nonneg_left h3 w.hz]

theorem start_window (hw : w.e=true) {f : ℕ → ℝ} (hd : Antitone f) (j : ℕ) :
    (3-w.z)*window f j ≤ 3*w.start (up f j) := by
  simp only [window,start,value_one,hw,Bool.toNat_true,Nat.cast_one,up,zero_add,
    show 1+j=j+1 by omega,show 2+j=j+2 by omega]
  linarith only [mul_le_mul_of_nonneg_left (hd (by omega : j ≤ j+2)) w.hz,
    mul_le_mul_of_nonneg_left (hd (by omega : j+1 ≤ j+2)) w.hz]

theorem start_bound (hw : w.e=true) {f : ℕ → ℝ} (hd : Antitone f) (j : ℕ) :
    (3-w.z)*w.value (j+1) f ≤ w.total (j+1)*w.start (up f j) := by
  linarith only [mul_le_mul_of_nonneg_left (w.window_bound hw hd j)
    (show 0 ≤ 3-w.z by linarith [w.hz']),
    mul_le_mul_of_nonneg_left (w.start_window hw hd j) (w.total_nn (j+1))]

theorem even_gain {f : ℕ → ℝ} (hf : Ordered f) (hn : ∀ i, 0 ≤ f i) (hd : Antitone f)
    (j : ℕ) (hj : Even j) (hr : 1 ≤ j+w.e.toNat) :
    w.charge j*w.value (j+w.e.toNat) f^2 ≤
      w.total (j+w.e.toNat)^2*w.defect (j+w.e.toNat-1) f := by
  have hu := w.value_upper hd j
  have hb := w.value_nn (j+w.e.toNat) hn
  have hp := pow_nonneg w.hz j
  obtain ⟨i,rfl⟩ : ∃ i, j=2*i := even_iff_exists_two_mul.mp hj
  cases hw : w.e with
  | false =>
    cases i with
    | zero => simp [hw] at hr
    | succ i =>
      have hh := w.defect_odd hf i
      simp only [start,hw,Bool.toNat_false,Nat.cast_zero,zero_mul,zero_sub,up,
        show 2+2*i=2*i+2 by omega] at hh
      have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu 2) hp
      simp only [charge,hw,Bool.false_eq_true,ite_false,mul_one,Bool.toNat_false,add_zero,
        Nat.mul_succ,show 2*i+2-1=2*i+1 by omega] at hl ⊢
      rw [pow_succ w.z (2*i+1)] at hl ⊢
      linarith only [hl,mul_le_mul_of_nonneg_left hh (sq_nonneg (w.total (2*i+2)))]
  | true =>
    have hh := w.defect_even hf i
    simp only [hw,Bool.toNat_true,charge,ite_true,Nat.add_sub_cancel] at hu hb ⊢
    have hv := mul_le_mul (w.start_bound hw hd (2*i)) hu hb
      ((mul_nonneg (show 0 ≤ 3-w.z by linarith [w.hz']) hb).trans (w.start_bound hw hd (2*i)))
    linarith only [mul_le_mul_of_nonneg_left hv hp,
      mul_le_mul_of_nonneg_left hh (sq_nonneg (w.total (2*i+1)))]

end Law

end Patterns.Four
