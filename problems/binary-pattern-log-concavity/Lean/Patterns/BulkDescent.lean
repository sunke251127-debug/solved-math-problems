import Patterns.BulkOrder
import Patterns.BulkTransport
import Patterns.LocalFloor

/-!
# Propagation to every larger activity

The comparison takes place at two different radii with the same
monomer fraction. No uniqueness of the minimizing radius is used.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted.LocalAxis Set

variable {P p : ℕ} {x y z w e : ℝ}

private lemma quot {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hl : a ≤ b) (hu : b ≤ d) (ht : a-c < b-d) : a/c < b/d := by
  rw [div_lt_div_iff₀ hc hd]
  linarith only [mul_lt_mul_of_pos_left ht hb,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem lower_radius (hp : 0 < p) (hx : 0 < x) (h : x < y) (hy : y < 1)
    (he : 0 < e) (he' : e < 1) (hl : slope p y e ^ 2 ≤ spread p y e) :
    slope p x e ^ 2 / spread p x e < slope p y e ^ 2 / spread p y e := by
  have h1 := h.trans hy
  have h2 := hx.trans h
  have hm := mean_mono hp ⟨hx,h1⟩ ⟨h2,hy⟩ h.le
  have hs : slope p x e ≤ slope p y e := by
    unfold slope
    linarith only [geom_lt hx h hy, mul_le_mul_of_nonneg_left hm he.le]
  have hi : 0 < slope p x e := by
    linarith only [slope_lower hp hx h1 he he',mean_nonneg hp hx h1,geom_pos hx h1]
  exact quot (sq_pos_of_pos (hi.trans_le hs)) (spread_pos hp hx h1 he he')
    (spread_pos hp h2 hy he he') (pow_le_pow_left₀ hi.le hs 2) hl
    (gap_order hp hx h hy he he')

theorem descent (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z)
    (hw : z < w) (hl : profile p x z ≤ 1) :
    ∃ y ∈ Ioo 0 x, profile p y w < profile p x z := by
  have h3 : 3 ≤ p := by
    by_contra! h'
    exact hl.not_gt (short_profile hp (by omega) hx.1 hx.2 hz)
  obtain ⟨y,hy,he⟩ := smaller h3 hx.1 hx.2 hz hw
  obtain ⟨ha,hb⟩ := share_bounds hp hx.1 hx.2 hz
  refine ⟨y,hy,?_⟩
  unfold profile
  rw [he]
  exact lower_radius hp hy.1 hy.2 hx.2 ha hb
    ((div_le_one (spread_pos hp hx.1 hx.2 ha hb)).mp hl)

theorem bulk_decreases (hp : 1 ≤ P) (hz : 0 < z) (hw : z < w)
    (hl : bulk P z < 1) : bulk P w < bulk P z := by
  obtain ⟨p,hp',x,hx,hh⟩ := bulk_dip hp hz hl
  have hi := radii_inside hz hx
  obtain ⟨y,hy,he⟩ := descent (hp.trans hp'.1) hi hz hw (hh.trans_le hl.le)
  exact (bulk_le hp (hz.trans hw) hp'.1 ⟨hy.1,hy.2.trans hi.2⟩).trans_lt (he.trans_eq hh)

end Patterns.Density.Barrier
