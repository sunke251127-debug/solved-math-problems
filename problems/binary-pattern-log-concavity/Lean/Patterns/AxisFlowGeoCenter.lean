import Patterns.AxisFlowGeoMargin
import Patterns.AxisFlowGeoIdentify

/-!
# Choosing the binomial length as the independent variable

Set q = 1−s/M. The left endpoint is 47ps/200.
At this point the tilted mean cost of an ordinary
slot is at most half the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem center_tilt (hp : 55 ≤ p) (hs : 256 ≤ s) (hm : 47/200*(p:ℝ)*s ≤ M) :
    Tilt s (1-(s:ℝ)/M) M := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 10*(s:ℝ) ≤ M := by
    linarith only [hm,mul_le_mul_of_nonneg_right hp' hs'.le,hs']
  have ht : 0 < M := by linarith
  refine ⟨hs,?_,sub_lt_self _ (div_pos hs' ht),ht,?_⟩
  · have hh : (s:ℝ)/M ≤ 1/10 := (div_le_iff₀ ht).mpr (by linarith)
    linarith only [hh]
  rw [sub_sub_cancel,div_mul_cancel₀ _ ht.ne']

theorem Tilt.center_scale (h : Tilt s q M) (hp : 0 < p) :
    M = (timeScale p q+1/(p:ℝ)/2)*p*s := by
  have hl := sub_pos.mpr h.upper
  rw [timeScale_eq hp h.upper,← h.eq]
  field_simp

theorem Tilt.time_lower (h : Tilt s q M) (hp : 55 ≤ p) (hm : 47/200*(p:ℝ)*s ≤ M) :
    9/40 ≤ timeScale p q := by
  have hp' : 0 < p := by omega
  have hs' := h.s_pos
  have hb := geometric_band hp h.q_pos h.upper
  have he : 47/200 ≤ timeScale p q+1/(p:ℝ)/2 := by
    rw [h.center_scale hp'] at hm
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hm hs') (by positivity)
  linarith only [he,hb.width]

theorem initial_cost (h : ∀ q, 0 < q → q < 1 → VarianceLine p i q (E q) (V q))
    (hp : 55 ≤ p) (hs : 256 ≤ s) (he : M=47/200*(p:ℝ)*s) :
    E (1-(s:ℝ)/M) ≤ i*(p:ℝ)/2 := by
  have ht := center_tilt hp hs he.ge
  have hp' : 0 < p := by omega
  have hs' := ht.s_pos
  have hf : timeScale p (1-(s:ℝ)/M)+1/(p:ℝ)/2=47/200 := by
    apply mul_right_cancel₀ (by positivity : (p:ℝ) ≠ 0)
    apply mul_right_cancel₀ hs'.ne'
    exact (ht.center_scale hp').symm.trans he
  have hd := initial_displacement hp ht.q_pos ht.upper hf
  obtain ⟨l,hl,_,hh,_⟩ := h _ ht.q_pos ht.upper
  rw [hh]
  exact sub_le_self _ (mul_nonneg hl hd)

end Patterns.Weighted.AxisFlow
