import Patterns.AxisFlowThinMean

/-!
# A necessary signed combination at a small share

The coefficient of the central count can have
either sign. The subtraction of eleven tenths allows
for the square root of the flat factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinCoeff (R w : ℝ) := 4*(R-1)*w-11/10

def thinBound (R w : ℝ) := 4*R*w+11/10

theorem thin_coeff (hr : 4 ≤ R) (hw : 0 ≤ w) :
    |thinCoeff R w| ≤ thinBound R w := by
  rw [thinCoeff,thinBound,abs_le]
  constructor <;> linarith only [hw,mul_le_mul_of_nonneg_right hr hw]

theorem ArcPanel.thin (A : ArcPanel) (hz : 0 ≤ z) (hi : 0 < c.row z c.k)
    (hk : 4 ≤ c.k) (hj : c.k ≤ j) (ht : 0 ≤ t)
    (hg : c.gap z ≤ oddGap j t) (hw : 0 ≤ w) (hu : w < 1)
    (hl : 4*w ≤ (1-w)^2*loss j t) :
    (1-w)*(2*(A.basic c z (saddleScale c)).curv)+thinCoeff (slotsAt c) w ≤ 0 := by
  have hp (i : ℕ) : 0 ≤ A.val c z i :=
    mul_nonneg (div_nonneg (pow_nonneg A.scale_pos.le _) (pow_nonneg A.scale_pos.le _))
      (div_nonneg (c.row_nonneg _ hz) hi.le)
  obtain ⟨hs,ht',hn⟩ := slot_range c
  have hr : (4:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans hs
  have hb : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (by omega : slotsAt c ≤ c.k+1)
  have hc : (c.k:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast (by omega : c.k+1 ≤ j+1)
  have hd := thin_mean (u:=A.val c z (c.k-1)) (v:=A.val c z (c.k+1)) hr hb hc ht
    (by rw [A.product]; exact hg)
  have he := thin_linear hr (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))
    hw hu hl hd
  rw [A.basic_eq c hz,thinCoeff]
  simp only [arcTriple,A.center hi,saddle_scale_sq]
  linarith only [he,hw]

end Patterns.Weighted.AxisFlow
