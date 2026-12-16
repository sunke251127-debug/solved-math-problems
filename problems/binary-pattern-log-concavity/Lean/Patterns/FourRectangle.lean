import Patterns.FourRow

/-! Two successive reverse minors reduce the diagonal comparison to a
horizontal one. The Newton capacity yields the extra factor (t+1)/t. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

theorem newton (n r s t : ℕ) (hn : 2*r ≤ n)
    (hcap : n-2*r+3*w.depth r/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 0 < w.entry n r s) :
    w.entry n r (s-1)*w.entry n r (s+1)*((s:ℝ)+1)*((t:ℝ)+1) ≤
      w.entry n r s^2*s*t := by
  rcases (w.entry_nn n r (s-1)).eq_or_lt with hl|hl
  · rw [← hl]
    simp only [zero_mul]
    positivity
  have hv := (w.certificate n r hn).step (s-1) hl (by rwa [Nat.sub_add_cancel hs])
  rw [Nat.sub_add_cancel hs,show s-1+2=s+1 by omega,hcap,Nat.cast_add,
    Nat.cast_sub hs,Nat.cast_one,Real.rpow_one,Real.rpow_one,
    show (s:ℝ)-1+0+2=s+1 by ring,show (s:ℝ)+t-(s-1)=t+1 by ring] at hv
  field_simp at hv
  linarith only [hv]

theorem rectangle (n r s t : ℕ) (hr : 1 ≤ r) (hnum : 2*r ≤ n)
    (hcap : n-2*r+3*w.depth r/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hu : 0 < w.entry n r s) :
    ((s:ℝ)+1)*((t:ℝ)+1)*(w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)) ≤
      (s:ℝ)*t*(w.entry n (r-1) s*w.entry n (r+1) s) := by
  have hl := w.entry_minor n (r-1) (s-1)
  rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs] at hl
  have hr' := w.entry_minor n r s
  have hv := w.newton n r s t hnum hcap hs ht hu
  have hb := mul_le_mul hl hr' (mul_nonneg hu.le (w.entry_nn _ _ _))
    (mul_nonneg (w.entry_nn _ _ _) (w.entry_nn _ _ _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((s:ℝ)+1)*((t:ℝ)+1) by positivity)
  have hn := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (w.entry_nn n (r-1) s) (w.entry_nn n (r+1) s))
  nlinarith only [hm,hn]

end Law

end Patterns.Four
