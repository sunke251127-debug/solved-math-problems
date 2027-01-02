import Patterns.AxisBandEdge
import Patterns.ContactSmooth

/-!
# One-sided comparison at a minimum

Two smooth functions agree at a positive weight. Comparing them
on one side orders their negative derivatives with respect to
log weight. The comparison may be non-strict throughout.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Filter Set Topology

variable {P K J : ℕ} {t : ℝ} {c : Center} {f g : ℝ → ℝ}

def fall (f : ℝ → ℝ) (t : ℝ) := -(deriv f t) * t

theorem left_order (ht : 0 < t) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (he : f t = g t)
    (hl : ∀ᶠ z in 𝓝[<] t, f z ≤ g z) : fall f t ≤ fall g t := by
  have hd : deriv g t ≤ deriv f t := by
    by_contra! hn
    have hx : Drops (f-g) t :=
      ⟨_,(hf.hasDerivAt.sub hg.hasDerivAt).hasDerivWithinAt,sub_neg.mpr hn⟩
    have hh := hx.left_pos (show (f-g) t = 0 from sub_eq_zero.mpr he)
    obtain ⟨z,hz,hz'⟩ := (hl.and hh).exists
    exact hz.not_gt (sub_pos.mp (show 0 < f z - g z from hz'))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hd) ht.le

theorem right_order (ht : 0 < t) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (he : f t = g t)
    (hr : ∀ᶠ z in 𝓝[>] t, f z ≤ g z) : fall g t ≤ fall f t := by
  have hd : HasDerivWithinAt (f-g) (deriv f t - deriv g t) (Ioi t) t :=
    (hf.hasDerivAt.sub hg.hasDerivAt).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi t \ {t} = Ioi t by
      ext y
      simp only [mem_Ioi]
      exact and_iff_left_of_imp fun hy => hy.ne'] at hd
  have hx : deriv f t - deriv g t ≤ 0 := by
    apply le_of_tendsto hd
    filter_upwards [hr,self_mem_nhdsWithin] with z hz hu
    rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,he,sub_self,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz)
      (sub_nonneg.mpr (show t < z from hu).le)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_nonpos.mp hx)) ht.le

theorem Edge.upper (h : Edge P K J .left t c) (ht : 0 < t)
    (hg : DifferentiableAt ℝ g t) (he : reference P K t = g t)
    (hs : ∀ z, reference P K z ≤ g z) : fall c.gap t ≤ fall g t := by
  have hc := h.2.2.2.1
  apply left_order ht (center_smooth hc.1.2.1) hg (hc.1.2.2.trans he)
  exact hc.2.mono fun z hz => hz.2.2.le.trans (hs z)

theorem Edge.lower (h : Edge P K J .right t c) (ht : 0 < t)
    (hg : DifferentiableAt ℝ g t) (he : reference P K t = g t)
    (hs : ∀ z, reference P K z ≤ g z) : fall g t ≤ fall c.gap t := by
  have hc := h.2.2.2.1
  apply right_order ht (center_smooth hc.1.2.1) hg (hc.1.2.2.trans he)
  exact hc.2.mono fun z hz => hz.2.2.le.trans (hs z)

end Patterns.Weighted.AxisBand
