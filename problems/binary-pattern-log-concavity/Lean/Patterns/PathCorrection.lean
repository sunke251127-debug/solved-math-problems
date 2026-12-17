import Patterns.PathOdd
import Patterns.PathDiagonal

/-! An explicit finite-length improvement over the limiting gap. -/

noncomputable section
namespace Patterns.EdgePath.Law
variable (w : Law)

private theorem linear_mass (r : ℕ) : ((r:ℝ)+1)*w.z ≤ w.total (r+2) := by
  induction r with
  | zero => simp only [Nat.cast_zero,zero_add,one_mul,total_two]; linarith [show w.z ≤ w.c from w.hzc]
  | succ r ih =>
    have hc := w.total_mono (show 1 ≤ r+1 by omega)
    rw [total_one] at hc
    rw [show r+1+2=r+3 by omega, total_step]
    push_cast
    linarith only [ih, mul_le_mul_of_nonneg_left hc w.hz]

private theorem even_cost (h s : ℕ) (hh : 1 ≤ h) (hs : s ≤ 2*h+3) :
    (s:ℝ)*(w.total (2*h+2)^2-w.total (2*h+1)*w.total (2*h+3)) ≤
      4*w.total (2*h+2)^2 := by
  rw [w.total_even]
  have ha := w.linear_mass (2*h)
  push_cast at ha
  have hz := pow_le_pow_of_le_one w.hz w.z_le (show 2 ≤ 2*h by omega)
  have ht : w.z^(2*h)*w.seed ≤ w.z^2*2 :=
    mul_le_mul hz (by linarith [w.seed_le,w.hz]) w.seed_nn (sq_nonneg _)
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (s:ℝ) ≤ 2*h+3 := by exact_mod_cast hs
  have h₃ : (s:ℝ)*2 ≤ 4*(2*(h:ℝ)+1)^2 := by nlinarith
  have h₄ := pow_le_pow_left₀ (mul_nonneg (by positivity) w.hz) ha 2
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg w.z),h₄]

private theorem odd_cost {X C P a b d H e s : ℝ}
    (he : 0 ≤ e) (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : C^2-P = -d)
    (ha : -d*(a*b) ≤ X^2-H)
    (hb : s*d*C^2*e*(a*b) ≤ X^2*(4*C^2+e*s*d)) :
    s*e*C^2*H ≤ (s*e*P + 4*C^2 - s*(C^2-P))*X^2 := by
  have hp : P = C^2+d := by linarith
  rw [hp]
  nlinarith only [hb,mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg hs he) (sq_nonneg C)),
    mul_nonneg (mul_nonneg hs hd) (sq_nonneg X)]

private theorem corrected (n r s e : ℕ) (hr : 9 ≤ r) (hs : 1 ≤ s) (hk : s ≤ r+1)
    (hd : w.c=w.z ∨ s+1 ≤ r) (hn : n=(r+1)/2+s+e) (hN : r ≤ n) :
    (s:ℝ)*e*w.total r^2*(w.entry n (r-1) s*w.entry n (r+1) s) ≤
      ((s:ℝ)*e*(w.total (r-1)*w.total (r+1)) + 4*w.total r^2 -
        s*(w.total r^2-w.total (r-1)*w.total (r+1)))*w.entry n r s^2 := by
  by_cases hpar : r%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+2 := ⟨r/2-1,by omega⟩
    rw [show 2*h+2-1=2*h+1 by omega]
    have ht := w.even_horizontal h (test n s) (test_anti _ _) (test_nn _ _) (test_ordered _ _)
    have hm := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ (s:ℝ)*e by positivity)
    have hc := mul_le_mul_of_nonneg_right (w.even_cost h s (by omega) hk)
      (sq_nonneg (w.entry n (2*h+2) s))
    unfold entry at hc ⊢
    nlinarith only [hm,hc]
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+3 := ⟨r/2-1,by omega⟩
    rw [show 2*h+3-1=2*h+2 by omega]
    have hdef := w.odd_defect h (test n s) (test_ordered n s) (test_nn _ _) (test_anti _ _)
    apply odd_cost (Nat.cast_nonneg e) (Nat.cast_nonneg s) (w.loss_nn h) (w.total_odd h) hdef
    by_cases he : e=0
    · simp only [he,Nat.cast_zero, mul_zero, zero_mul, add_zero]
      positivity
    exact w.odd_slack_large n h s e hs hk (hd.imp_right fun _ => by omega)
      (by omega) (by omega) hN (by omega)

/-- A correction of (s-4)/(e+1) at every supported entry on a long path.
Here e is the excess above the shortest possible length. -/
theorem corrected_gap (n r s e : ℕ) (hr : 9 ≤ r) (hs : 1 ≤ s) (hl : r ≤ s+2)
    (hk : s ≤ r+1) (hd : w.c=w.z ∨ s+1 ≤ r)
    (hn : n=(r+1)/2+s+e) (hu : 0 < w.entry n r s) :
    1+(s:ℝ)*(w.total r^2 - w.total (r-1)*w.total (r+1))/w.total r^2 +
        ((s:ℝ)-4)/((e:ℝ)+1) ≤
    ((s:ℝ)+1)*(1-w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)/w.entry n r s^2) := by
  have hN : r ≤ n := by omega
  have hR : ((s:ℝ)+1)*((e:ℝ)+1)*(w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)) ≤
      (s:ℝ)*e*(w.entry n (r-1) s*w.entry n (r+1) s) := by
    rcases (w.entry_nn n (r+1) (s+1)).eq_or_lt with h | h
    · rw [← h,mul_zero,mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (w.entry_nn _ _ _) (w.entry_nn _ _ _))
    have ht := w.entry_range _ _ _ (by omega) h
    exact w.rectangle n r s e (by omega) hN hs (by omega) hn hu
  have hC := w.corrected n r s e hr hs hk hd hn hN
  have hc := w.total_pos r
  field_simp
  nlinarith only [hC,mul_le_mul_of_nonneg_left hR (sq_nonneg (w.total r))]

end Patterns.EdgePath.Law
