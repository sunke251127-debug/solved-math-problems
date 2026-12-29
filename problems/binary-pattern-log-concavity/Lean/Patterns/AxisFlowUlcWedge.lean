import Patterns.AxisFlowUlcSplit

/-!
# Comparing the correction with either shifted ramp

Only the decreasing half of the cubic correction is needed. The shifted
ramps may start anywhere on that half. Convolution preserves the comparison
after accounting for a positive constant term by one extra translation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_order (hd : d ≤ a) : Precedes (hitWedge d) (hitLag a hitRamp) := by
  intro i j hij
  unfold hitLag
  by_cases ha : a ≤ i
  · rw [if_pos ha,if_pos (ha.trans hij),ramp_eval,ramp_eval]
    have hw : hitWedge d j ≤ hitWedge d i := by
      rw [wedge_right (hd.trans ha),wedge_right (hd.trans (ha.trans hij))]
      exact_mod_cast Nat.choose_le_choose 3 (show 2*d+3-j ≤ 2*d+3-i by omega)
    exact mul_le_mul hw (add_le_add (Nat.cast_le.mpr (Nat.sub_le_sub_right hij a)) le_rfl)
      (by positivity) (wedge_nn _ _)
  rw [if_neg ha,mul_zero]
  apply mul_nonneg (wedge_nn _ _)
  split
  · rw [ramp_eval]
    positivity
  exact le_rfl

theorem HitBase.keep (h : HitBase f) (hg : Precedes F G) :
    Precedes (F ⊛ f) (G ⊛ f) := by
  intro i j hij
  have hc := hg.product h.kernel (i+1) (j+1) (by omega)
  rw [Length.comm F,Length.comm G,prior_product,prior_product,prior_product,prior_product,
    Length.comm f F,Length.comm f G] at hc
  exact hc

theorem HitBase.wedge (h : HitBase f) (hd : d ≤ a) (s : ℕ) :
    Precedes (hitWedge d ⊛ hitPile f s) (hitLag a (hitPile f (s+2))) := by
  have hc := (h.smooth s).keep (wedge_order hd)
  rwa [lag_left,ramp_pile] at hc

theorem HitBase.square_order (h : HitBase f) (d s : ℕ) :
    Precedes (hitSquare d ⊛ hitPile f (s+2)) (hitLag (d+1) (hitPile f (s+2))) := by
  rw [square_pile]
  intro i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h.wedge (Nat.le_succ d) s i j hij]

end Patterns.Weighted.AxisFlow
