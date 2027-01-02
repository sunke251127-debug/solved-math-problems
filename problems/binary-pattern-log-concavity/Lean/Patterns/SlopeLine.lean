import Patterns.SlopeOptimal
import Patterns.ContactFinite

/-!
# Single crossing of a descending affine gap

A decrease strictly faster than the optimal rate gives a strictly
decreasing difference from the reference. The comparison at zero
and the lower supporting line bracket a unique positive crossing.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Joint Ray Set

variable {P K : ℕ} {a b t x : ℝ}

def diff (P K : ℕ) (a b x : ℝ) := (a-b*x) - reference P K x

theorem decreasing (hp : 1 ≤ P) (hb : rate P (firstOddAtLeast K) < b) :
    StrictAntiOn (diff P K a b) (Ici 0) := by
  intro y hy z _ h
  unfold diff
  linarith only [(fall hp K hy h.le).2,mul_lt_mul_of_pos_right hb (sub_pos.mpr h)]

theorem contact_of_le (hk : 1 ≤ K) (ha : scale 1 K < a) {u : ℝ} (hu : 0 < u)
    (h₂ : diff P K a b u ≤ 0) :
    ∃ v : ℝ, 0 < v ∧ a-b*v = reference P K v := by
  have h₁ : 0 < diff P K a b 0 := by
    rw [diff,mul_zero,sub_zero,reference_zero _ hk]
    exact sub_pos.mpr ha
  have hc : ContinuousOn (diff P K a b) (Icc 0 u) :=
    fun z hz => ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
      (reference_continuousAt P K hz.1)).continuousWithinAt
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hu.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨h₂,h₁.le⟩)
  have hv' : 0 < v := by
    apply lt_of_le_of_ne hv.1
    intro e
    rw [← e] at he
    exact h₁.ne he.symm
  exact ⟨v,hv',sub_eq_zero.mp he⟩

theorem cutoff (hp : 1 ≤ P) (hk : 1 ≤ K) (ha : scale 1 K < a)
    (hb : rate P (firstOddAtLeast K) < b) :
    ∃! t : ℝ, 0 < t ∧ a-b*t = reference P K t := by
  let r := rate P (firstOddAtLeast K)
  let u := (a-scale 1 K)/(b-r)
  have hr : r < b := hb
  have hu : 0 < u := div_pos (sub_pos.mpr ha) (sub_pos.mpr hr)
  have h₂ : diff P K a b u ≤ 0 := by
    have he : u*(b-r) = a-scale 1 K := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    have hl : scale 1 K - r*u ≤ reference P K u := lower hp hk hu.le
    unfold diff
    linarith only [he,hl]
  obtain ⟨v,hv',he⟩ := contact_of_le hk ha hu h₂
  refine ⟨v,⟨hv',he⟩,?_⟩
  rintro w ⟨hw,hw'⟩
  exact (decreasing (a:=a) hp hb).injOn hw.le hv'.le
    ((sub_eq_zero.mpr hw').trans (sub_eq_zero.mpr he).symm)

theorem before (hp : 1 ≤ P) (hb : rate P (firstOddAtLeast K) < b)
    (hx : 0 ≤ x) (he : a-b*t = reference P K t) (h : x < t) :
    reference P K x < a-b*x := by
  have hh := decreasing (a:=a) hp hb hx (hx.trans h.le) h
  unfold diff at hh
  linarith only [hh,he]

theorem after (hp : 1 ≤ P) (hb : rate P (firstOddAtLeast K) < b)
    (ht : 0 ≤ t) (he : a-b*t = reference P K t) (h : t < x) :
    a-b*x < reference P K x := by
  have hh := decreasing (a:=a) hp hb ht (ht.trans h.le) h
  unfold diff at hh
  linarith only [hh,he]

structure Descends (P K : ℕ) (c : Center) : Prop where
  fits : c.fits P K
  support : ∀ z : ℝ, 0 ≤ z → 0 < c.row z c.k
  line : ∃ a b : ℝ, rate P (firstOddAtLeast K) < b ∧
    ∀ z : ℝ, 0 ≤ z → c.gap z = a-b*z

end Patterns.Weighted.Slope
