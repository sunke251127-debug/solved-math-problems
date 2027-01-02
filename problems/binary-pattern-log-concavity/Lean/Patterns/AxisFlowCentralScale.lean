import Patterns.AxisFlowGeoRange

/-!
# An order-relative variance bound without the tilt parameter

Completing one square simultaneously pays for the
displacement of the conditional mean and the variance.
This avoids replacing the mean by a uniform lower bound
before making the comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem scaled_variance (hs : 276 ≤ S) (hv : 0 ≤ V)
    (hc : S*(V+(H-M)^2) ≤ M^2/2) :
    (S+1)*V ≤ 503/1000*H^2 := by
  have hp : 0 < S := by linarith
  have hl : (2*S-1)*V ≤ H^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2*S-1),
      sq_nonneg ((2*S-1)*M-2*S*H)]
  linarith only [hl,mul_le_mul_of_nonneg_right hs hv,hv]

theorem relative_scale (hp : 55 ≤ P) (hs : 277 ≤ S)
    (hh : 205/1000*S*P ≤ H) (hu : S*V ≤ 503/1000*(H-1/2+S)^2) :
    S*V ≤ 548/1000*H*(H+S) := by
  have hs' : 0 ≤ S := by linarith
  have hl : 11275/1000*S ≤ H := by
    linarith only [hh,mul_le_mul_of_nonneg_left hp hs']
  have ht : 0 ≤ H := by linarith only [hl,hs]
  have hw : 503/1000*(H+S) ≤ 548/1000*H := by linarith only [ht,hl,hs]
  linarith only [hu,mul_le_mul_of_nonneg_right hw (add_nonneg ht hs'),ht,hs]

theorem Concentrated.minimum (h : Concentrated F n s q M v)
    (hp : 55 ≤ p) (hs : 276 ≤ s) (hm : 47/200*(p:ℝ)*s ≤ M) :
    205/1000*((s:ℝ)+1)*p ≤ freeMean (weightedRow F n) s := by
  have hs' : (276:ℝ) ≤ s := by exact_mod_cast hs
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  have ht := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hp')
  linarith only [(abs_le.mp h.location).1,hm,ht,hp',hs']

theorem Concentrated.order_bound (h : Concentrated F n s q M v)
    (hp : 55 ≤ p) (hs : 276 ≤ s) (hm : 47/200*(p:ℝ)*s ≤ M) :
    ((s:ℝ)+1)*spread (weightedRow F n) s ≤
    548/1000*freeMean (weightedRow F n) s*(freeMean (weightedRow F n) s+((s:ℝ)+1)) := by
  have hs' : (276:ℝ) ≤ s := by exact_mod_cast hs
  apply relative_scale (by exact_mod_cast hp : (55:ℝ) ≤ p) (by linarith)
    (h.minimum hp hs hm)
  apply scaled_variance (M:=M) hs' h.spread_nn
  convert h.control using 1
  ring

end Patterns.Weighted.AxisFlow
