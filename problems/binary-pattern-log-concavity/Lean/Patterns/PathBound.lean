import Patterns.PathOdd
import Patterns.PathDiagonal

/-! The sharp finite inequality for weighted path diagonals. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable (w : Law)

private theorem odd_algebra {C P X d e a b H : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hc : 0 < C) (hx : 0 < X) (ht : C^2-P = -d)
    (hdet : -(d)*(a*b) ≤ X^2-H)
    (hb : d*C^2*e*(a*b) ≤ X^2*(C^2+e*d)) :
    e*C^2*H < (e+1)*P*X^2 := by
  have hh := mul_le_mul_of_nonneg_left hdet (mul_nonneg he (sq_nonneg C))
  have hp : P = C^2+d := by linarith
  rw [hp]
  rcases hd.eq_or_lt with h | h
  · subst d
    nlinarith only [hh, mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hx)]
  · nlinarith only [hh,hb,mul_pos h (sq_pos_of_pos hx)]

private theorem comparison (n r s e : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hk : s ≤ r+1) (hd : w.c=w.z ∨ s+1 ≤ r)
    (hn : n=(r+1)/2+s+e) (he : 1 ≤ e) (hN : r ≤ n) (hu : 0 < w.entry n r s) :
    (e:ℝ)*w.total r^2*(w.entry n (r-1) s*w.entry n (r+1) s) <
      ((e:ℝ)+1)*(w.total (r-1)*w.total (r+1))*w.entry n r s^2 := by
  by_cases h₁ : r=1
  · subst r
    exact w.first_comparison n s e hk hn hu
  by_cases h₂ : r%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+2 := ⟨r/2-1,by omega⟩
    rw [show 2*h+2-1=2*h+1 by omega]
    have hb := w.even_horizontal h (test n s) (test_anti _ _) (test_nn _ _) (test_ordered _ _)
    have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) e)
    have hx := mul_pos (mul_pos (w.total_pos (2*h+1)) (w.total_pos (2*h+3))) (sq_pos_of_pos hu)
    unfold entry at hx ⊢
    nlinarith only [hc,hx]
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+3 := ⟨r/2-1,by omega⟩
    have hn' : n=h+2+s+e := by omega
    rw [show 2*h+3-1=2*h+2 by omega]
    have hdef := w.odd_defect h (test n s) (test_ordered n s) (test_nn _ _) (test_anti _ _)
    have hp : w.c=w.z ∨ s ≤ 2*h+2 := hd.imp_right fun _ => by omega
    have hsl := w.odd_slack n h s e hs (by omega) hp hn' he hN
    exact odd_algebra (Nat.cast_nonneg _) (w.loss_nn h) (w.total_pos (2*h+3)) hu
      (w.total_odd h) hdef hsl

/-- All finite supported columns strictly improve the ratio of path masses.
For equal edge weights the degree may be one higher than the path length. -/
theorem path_bound (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hl : r ≤ s+2)
    (hk : s ≤ r+1) (hd : w.c=w.z ∨ s+1 ≤ r) (hu : 0 < w.entry n r s) :
    ((s:ℝ)+1)*w.total r^2*(w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)) <
      (s:ℝ)*(w.total (r-1)*w.total (r+1))*w.entry n r s^2 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rcases (w.entry_nn n (r+1) (s+1)).eq_or_lt with h | h
  · rw [← h,mul_zero,mul_zero]
    exact mul_pos (mul_pos hs' (mul_pos (w.total_pos _) (w.total_pos _))) (sq_pos_of_pos hu)
  have ht := w.entry_range _ _ _ (by omega) h
  let e := n-(r+1)/2-s
  have he : 1 ≤ e := by dsimp [e]; omega
  have hen : n=(r+1)/2+s+e := by dsimp [e]; omega
  have hR := w.rectangle n r s e hr (by omega) hs he hen hu
  have hC := w.comparison n r s e hr hs hk hd hen he (by omega) hu
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (e:ℝ)+1 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg (w.total r)),
    mul_lt_mul_of_pos_left hC hs']

theorem path_gap (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hl : r ≤ s+2)
    (hk : s ≤ r+1) (hd : w.c=w.z ∨ s+1 ≤ r) (hu : 0 < w.entry n r s) :
    1+(s:ℝ)*(w.total r^2 - w.total (r-1)*w.total (r+1))/w.total r^2 <
    ((s:ℝ)+1)*(1-w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)/w.entry n r s^2) := by
  have h := w.path_bound n r s hr hs hl hk hd hu
  have hc := w.total_pos r
  field_simp
  nlinarith only [h]

end Law
end Patterns.EdgePath
