import Patterns.ResCassini

/-! At the exceptional weight, the Newton factor absorbs the entire odd loss. -/

noncomputable section
namespace Patterns.EdgePath.Balanced
open Law

private theorem compensate {h s E X u v a H : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s)
    (he : 0 ≤ E) (hx : 0 < X) (ha : 0 ≤ a) (hv : 0 ≤ v) (hd : s ≤ 2*h+2)
    (hl : a*(h+3)*v ≤ X) (hb : E*u ≤ (E+s)*v)
    (hc : -2*a^2*v*(u-v) ≤ X^2-H) : E*H < (E+1)*X^2 := by
  have hl' := pow_le_pow_left₀ (by positivity) hl 2
  have hlt : 2*s < (h+3)^2 := by nlinarith only [hd, hh, sq_nonneg h]
  have h₁ : E*(H-X^2) ≤ 2*s*(a*v)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hc he,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*a^2*v by positivity)]
  have h₂ : 2*s*(a*v)^2 < X^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (h+3))
    nlinarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hx),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*s by positivity)]
  nlinarith only [h₁.trans_lt h₂]

theorem horizontal (n r s e : ℕ) (hr : 2 ≤ r) (hs : s+1 ≤ r)
    (hen : n=(r+1)/2+s+e) (hu : 0 < balanced.entry n r s) :
    (e:ℝ)*(balanced.entry n (r-1) s * balanced.entry n (r+1) s) <
      ((e:ℝ)+1)*balanced.entry n r s^2 := by
  by_cases hp : r%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+2 := ⟨r/2-1, by omega⟩
    rw [show 2*h+2-1=2*h+1 by omega]
    have hc := even_nonneg h (test n s) (test_ordered n s) (test_anti n s) (test_nn n s)
    unfold defect at hc
    unfold Law.entry at hu ⊢
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) hc, sq_pos_of_pos hu]
  · obtain ⟨h,rfl⟩ : ∃ h, r=2*h+3 := ⟨r/2-1, by omega⟩
    rw [show 2*h+3-1=2*h+2 by omega]
    have hb := step_prev (m:=h+1) (s:=s) (e:=e) (n:=n) (by omega)
    have hd : (s:ℝ) ≤ 2*h+2 := by exact_mod_cast (show s ≤ 2*h+2 by omega)
    exact compensate (Nat.cast_nonneg h) (Nat.cast_nonneg s) (Nat.cast_nonneg e)
      hu (by positivity) (test_nn n s (h+2)) hd (minimal_term h n s) hb
      (odd_defect h (test n s) (test_ordered n s))

theorem strict (n r s : ℕ) (hs : 1 ≤ s) (hl : s+1 ≤ r) (hr : r ≤ s+2)
    (hu : 0 < balanced.entry n r s) :
    ((s:ℝ)+1)*(balanced.entry n (r-1) (s-1)*balanced.entry n (r+1) (s+1)) <
      (s:ℝ)*balanced.entry n r s^2 := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  rcases (balanced.entry_nn n (r+1) (s+1)).eq_or_lt with h|h
  · rw [← h, mul_zero, mul_zero]
    exact mul_pos hp (sq_pos_of_pos hu)
  have ht := balanced.entry_range _ _ _ (by omega) h
  let e := n-(r+1)/2-s
  have he : 1 ≤ e := by dsimp [e]; omega
  have hen : n=(r+1)/2+s+e := by dsimp [e]; omega
  have hR := balanced.rectangle n r s e (by omega) (by omega) hs he hen hu
  have hC := horizontal n r s e (by omega) hl hen hu
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (e:ℝ)+1 by positivity)
  nlinarith only [hR, mul_lt_mul_of_pos_left hC hp]

end Patterns.EdgePath.Balanced
