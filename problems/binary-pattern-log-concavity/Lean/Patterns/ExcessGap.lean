import Patterns.ExcessWords

/-!
# Cancellation across the three adjacent literal counts

Use the same central score and weight to normalize the two
neighboring scores. Two degrees cancel in pairs, while the
excess shifts in opposite directions by exactly three units.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis

variable {r m : ℕ} {c : Center} {u v : ℝ}

theorem balance (e : Bool) (u v : ℝ) (hr : 1 ≤ r) (hm : 3 ≤ m) :
    scale e u v (r-1) (m+3) * scale e u v (r+1) (m-3) = scale e u v r m ^ 2 := by
  rw [scale,scale,scale,div_mul_div_comm,div_pow,mul_mul_mul_comm,mul_pow,
    ← pow_add,← pow_add,← pow_mul,← pow_mul,
    show r-1+(r+1)=r*2 by omega,show m+3+(m-3)=m*2 by omega,sq (if e then v else 1)]

theorem At.neighbors (h : At c c.k m) (hm : 3 ≤ m) :
    At c (c.k-1) (m+3) ∧ At c (c.k+1) (m-3) := by
  have hk := c.hk
  unfold At R S at h ⊢
  omega

theorem ratios (hp : c.p=1) (hu : 0 < u) (hv : 0 < v)
    (h : At c c.k m) (hm : 3 ≤ m) (hr : m+4 < R c c.k) :
    c.row (u^2) (c.k-1) * c.row (u^2) (c.k+1) / c.row (u^2) c.k ^ 2 =
      quotientAt (edge c) (R c c.k) (S c c.k) m (v^2)⁻¹ (v/(2*u)) := by
  have hk := c.hk
  have hr₁ : R c (c.k-1) = R c c.k - 1 := by unfold R; omega
  have hr₂ : R c (c.k+1) = R c c.k + 1 := by unfold R; omega
  have hs₁ : S c (c.k-1) = S c c.k - 1 := by unfold S; omega
  have hs₂ : S c (c.k+1) = S c c.k + 1 := by unfold S; omega
  obtain ⟨hl,hh⟩ := h.neighbors hm
  rw [words hp hu hv hl (by omega),words hp hu hv hh (by omega),words hp hu hv h (by omega),
    hr₁,hr₂,hs₁,hs₂,mul_mul_mul_comm,balance _ _ _ (by omega : 1 ≤ R c c.k) hm,
    mul_pow (scale (edge c) u v (R c c.k) m),
    mul_div_mul_left _ _ (pow_ne_zero 2 (scale_pos _ hu hv _ _).ne')]
  rfl

theorem identity (hp : c.p=1) (hu : 0 < u) (hv : 0 < v) (hk : (c.k:ℝ) = v^2)
    (h : At c c.k m) (hm : 3 ≤ m) (hr : m+4 < R c c.k) :
    -c.gap (u^2) / u^2 =
      rate (edge c) (R c c.k) (S c c.k) m (v^2)⁻¹ (v/(2*u)) := by
  rw [Center.gap,ratios hp hu hv h hm hr,hk,rate]
  have he : 4*(v/(2*u))^2*(1+(v^2)⁻¹) = (v^2+1)/u^2 := by
    field_simp
    norm_num
  rw [he]
  ring

end Patterns.Weighted.Excess
