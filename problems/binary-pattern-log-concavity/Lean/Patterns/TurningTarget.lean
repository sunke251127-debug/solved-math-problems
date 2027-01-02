import Patterns.TurningRates
import Patterns.TurningBound
import Patterns.ContactOdd
import Patterns.JointRate
import Patterns.SecondEndpoints

/-!
# The active column always has a strictly negative weight slope

The positive rate is for the first correction of the gap itself.
At the root the second term is the moment correction multiplied by
the same positive factor. The signs certified by integer arithmetic
can therefore be used directly in the switching theorem.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Second Filter Topology Set

structure Target (P K : ℕ) (c : Center) : Prop where
  base : c.base = true
  start : c.start = true
  length : c.p = P
  score : c.k = firstOddAtLeast K

variable {P K : ℕ} {c : Center} {t z : ℝ}

namespace Target

theorem fits (h : Target P K c) : c.fits P K := ⟨h.length.ge,h.score ▸ le_firstOddAtLeast K⟩

theorem odd (h : Target P K c) : c.k%2 = 1 := h.score ▸ firstOddAtLeast_odd K

theorem limit (h : Target P K c) (hz : 0 ≤ z) :
    (quotient c).val z 0 = oddGap c.k (z/(P:ℝ)^2) :=
  (quotient_limit c hz).trans (limit_eq _ h.base h.start h.length rfl h.odd)

theorem slope_term (h : Target P K c) (hz : 0 < z) :
    first (quotient c) z = ((c.k:ℝ)+1-oddGap c.k (z/(P:ℝ)^2)) *
      firstCoeff P (firstOddAtLeast K) z := by
  let w := c.atWeight z hz.le
  have hm : Eventual.bend w c.k = firstCoeff P (firstOddAtLeast K) z :=
    (bend_eq w h.base h.start h.length rfl h.odd).trans (by rw [h.score]; rfl)
  have hv := first_value c hz
  dsimp only at hv
  rw [limit_eq w h.base h.start h.length rfl h.odd,hm] at hv
  exact hv

theorem rate (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) :
    ∃ a, Rate (quotient c) t a := by
  have hp : 1 ≤ P := h.length ▸ c.hp
  have hj : 1 ≤ firstOddAtLeast K := h.score ▸ c.hk
  have h₀ : first (quotient c) t = 0 := by rw [h.slope_term ht,he,mul_zero]
  refine rate_of_bound (quotient_origin c ht.le) h₀ (slopeBound_pos hp ht.le) ?_
  have hu : ∀ᶠ z in 𝓝 t, z < t+1 := gt_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with z hz hu'
  have hz' := ht.trans (show t < z from hz)
  have hd := first_drop hp hj ht.le he hz hu'.le
  have hm : 1 ≤ (c.k:ℝ)+1-oddGap c.k (z/(P:ℝ)^2) := by
    have hk : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
    have hs : scale 1 c.k < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith only [hk,hs,odd_below c.hk (show 0 < z/(P:ℝ)^2 by positivity)]
  rw [h.slope_term hz',mul_div_assoc]
  have hn := hd.trans (neg_nonpos.mpr (slopeBound_pos hp ht.le).le)
  exact (mul_le_mul_of_nonpos_right hm hn).trans ((one_mul _).le.trans hd)

theorem curvature (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) :
    second (quotient c) t =
      ((c.k:ℝ)+1-oddGap c.k (t/(P:ℝ)^2))*Second.correction
        (c.atWeight t ht.le) (firstOddAtLeast K) := by
  let w := c.atWeight t ht.le
  have hb : Eventual.bend w c.k = 0 :=
    (bend_eq w h.base h.start h.length rfl h.odd).trans (by rw [h.score]; exact he)
  have hv := second_value c ht
  dsimp only [Second.coefficient] at hv
  rw [limit_eq w h.base h.start h.length rfl h.odd,hb] at hv
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,sub_zero] at hv
  exact hv.trans (by rw [← h.score]; rfl)

theorem certified (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hc : positiveCases P K) :
    0 < second (quotient c) t := by
  rw [h.curvature ht he]
  exact mul_pos (sub_pos.mpr (odd_lt_factor c.k (by positivity)))
    (positive_sign _ h.base h.start h.length hc ht he)

theorem positive_of_valid (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hk : 1 ≤ K) (hv : t ∈ valid P K)
    (hn : second (quotient c) t ≠ 0) : 0 < second (quotient c) t := by
  refine lt_of_le_of_ne ?_ hn.symm
  rw [h.curvature ht he]
  refine mul_nonneg (sub_nonneg.mpr (odd_lt_factor c.k (by positivity)).le) ?_
  exact le_of_not_gt fun hx =>
    excludes (c.atWeight t ht.le) h.base h.start h.length hk he hx hv

end Target
end Patterns.Weighted.Turning
