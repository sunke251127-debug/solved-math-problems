import Patterns.BulkRegion
import Patterns.BulkOdd
import Patterns.LocalBelow

/-!
# Strict separation from all interior profiles at every weight

A single permitted odd column supplies an upper bound on the reference.
At a dip H ≤ 1 use d = 1/H - 1 in the exponential estimate.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real Weighted Weighted.Axis Weighted.LocalAxis Set

variable {p P K : ℕ} {z x : ℝ}

theorem Region.price_lt (hc : Region P K) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z)
    {d : ℝ} (hd : 0 ≤ d) (hs : window P * exp (5.89*d) ≤ z) :
    (1+d)*reference P K z < 0.9999 := by
  obtain ⟨j,ho,hj,hl,hb⟩ := hc
  have ht := FiniteAxis.le_odd hp hk hz.le le_rfl hj ho
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity))
  apply price ho hl (by positivity) hd
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right hb (exp_pos (5.89*d)).le]

theorem Region.dip (hc : Region P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hp' : P ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) (he : profile p x z ≤ 1) :
    reference P K z < 0.9999 * profile p x z := by
  have hi := profile_pos (hp.trans hp') ⟨hx,h⟩ hz
  let d := 1 / profile p x z - 1
  have hd : 0 ≤ d := sub_nonneg.mpr ((one_le_div hi).mpr he)
  have hd' : (1+d)*profile p x z = 1 := by rw [show 1+d = 1/profile p x z by unfold d; ring,one_div,inv_mul_cancel₀ hi.ne']
  have ht := depth_bound (hp.trans hp') hx h hz hd hd'.le
  have hl := (mul_le_mul_of_nonneg_right (window_le (hp.trans hp') hp')
    (exp_pos (5.89*d)).le).trans ht.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+d by positivity)
  linarith only [hd',hc.price_lt hp hk hz hd hl]

theorem Region.strict (hc : Region P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hp' : P ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    reference P K z < profile p x z := by
  rcases le_total (profile p x z) 1 with he|he
  · linarith only [hc.dip hp hk hp' hx h hz he,profile_pos (hp.trans hp') ⟨hx,h⟩ hz]
  exact (below_one P K z).trans_le he

theorem Region.bulk_strict (hc : Region P K) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z) :
    reference P K z < bulk P z := by
  rcases (least_bulk hp hz).1 with h|⟨q,hq,x,hx,hh⟩
  · exact (below_one P K z).trans_eq h.symm
  exact (hc.strict hp hk hq hx.1 hx.2 hz).trans_eq hh

theorem bulk_high (hp : 1 ≤ P) (hz : 0 < z) (hu : z ≤ window P) : bulk P z = 1 := by
  apply (bulk_le_one hp hz).eq_of_not_lt
  intro hd
  obtain ⟨q,hq,x,hx,hh⟩ := bulk_dip hp hz hd
  have hi := radii_inside hz hx
  exact hd.not_ge ((profile_strict (hp.trans hq.1) hq.1 hi.1 hi.2 hz hu).le.trans_eq hh)

end Patterns.Density.Barrier
