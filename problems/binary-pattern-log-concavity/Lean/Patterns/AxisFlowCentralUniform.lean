import Patterns.AxisFlowCentralScale

/-!
# A width-relative variance bound when the tilt is large

Above 19/40 of the width per unit of order,
the geometric variance bound suffices. Below that
threshold the transferred half-square suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Concentrated.proportional (h : Concentrated F n s q M v)
    (hv : 0 ≤ v) (hu : v ≤ 38/100) (he : v*M^2 = 85/1000*((p:ℝ)*s)^2) :
    spread (weightedRow F n) s ≤ 113/1000*s*(p:ℝ)^2 := by
  have hh := h.relative hv
  rw [around_eq h.row_pos h.next_pos,he,← mul_assoc] at hh
  have ht := le_of_mul_le_mul_right hh h.row_pos
  have hx : 0 ≤ (1-5/8*v)*s := mul_nonneg (by linarith) (by positivity)
  apply le_of_mul_le_mul_left _ h.s_pos
  have hf := mul_le_mul_of_nonneg_right hu
    (mul_nonneg h.s_pos.le h.spread_nn)
  linarith only [ht,hf,sq_nonneg ((p:ℝ)*s),
    mul_nonneg hx (sq_nonneg (freeMean (weightedRow F n) s-(M-s-1/2)))]

theorem Concentrated.absolute (h : Concentrated F n s q M v)
    (ht : M ≤ 19/40*((p:ℝ)*s) ∨
      (s:ℝ)*F (geometric q*residual n M) ≤ 85/1000*((p:ℝ)*s)^2*F (geometric q)) :
    spread (weightedRow F n) s ≤ 113/1000*s*(p:ℝ)^2 := by
  rcases le_or_gt M (19/40*((p:ℝ)*s)) with hm|hm
  · apply le_of_mul_le_mul_left _ h.s_pos
    linarith only [h.variance,pow_le_pow_left₀ h.pos.le hm 2,sq_nonneg ((p:ℝ)*s)]
  let w := 85/1000*((p:ℝ)*s)^2/M^2
  have hp := h.pos
  have hw : w*M^2 = 85/1000*((p:ℝ)*s)^2 := div_mul_cancel₀ _ (by positivity)
  have hu : w ≤ 38/100 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    rw [hw]
    linarith only [pow_le_pow_left₀ (by positivity) hm.le 2,sq_nonneg ((p:ℝ)*s)]
  have hh : Concentrated F n s q M w :=
    ⟨h.toTilt,h.mono,h.mass,by linarith only [hu],by rw [hw]; exact ht.resolve_left hm.not_ge⟩
  exact hh.proportional (by unfold w; positivity) hu hw

theorem VarianceLine.budget (h : VarianceLine p i q u v)
    (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4)
    (ht : Tilt s q M) (hm : 19/40*((p:ℝ)*s) ≤ M) :
    s*v ≤ 85/1000*((p:ℝ)*s)^2 := by
  have hp' : 0 < p := by omega
  have hs' := ht.s_pos
  have hw : 17/40 ≤ timeScale p q := by
    rw [ht.center_scale hp',← mul_assoc] at hm
    have hh := le_of_mul_le_mul_right (le_of_mul_le_mul_right hm hs') (by positivity)
    linarith only [hh,(geometric_band hp ht.q_pos ht.upper).width]
  linarith only [mul_le_mul_of_nonneg_left (h.late hp ht.q_pos ht.upper hw) hs'.le,
    mul_le_mul_of_nonneg_right (slots_small hs hi) (show 0 ≤ (p:ℝ)^2*s by positivity),
    sq_nonneg ((p:ℝ)*s)]

end Patterns.Weighted.AxisFlow
