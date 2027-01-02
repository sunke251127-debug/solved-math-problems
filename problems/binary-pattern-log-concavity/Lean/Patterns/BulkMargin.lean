import Patterns.BulkSeparation
import Patterns.LocalScore

/-!
# One relative error for high scores

The level is independent of the weight and of P. The largest of
the two required indices works both for a genuine dip and for the
adjoined floor value 1.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted Weighted.Axis Weighted.LocalAxis

def level (K : ℕ) := max 9998 (K+1)

variable {P K : ℕ} {z : ℝ}

theorem room_bound (K : ℕ) : room (level K) ≤ 0.0001 := by
  have hh : (9998:ℝ) ≤ level K := by
    exact_mod_cast (show 9998 ≤ level K from le_max_left _ _)
  unfold room
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hh]

theorem floor_margin (P K : ℕ) (z : ℝ) : reference P K z < 1 - room (level K) := by
  have hh : (K:ℝ) < level K := by
    exact_mod_cast (show K < level K from (Nat.lt_succ_self K).trans_le (le_max_right _ _))
  apply lt_of_le_of_lt (FiniteAxis.le_flat (le_refl K) P z)
  have ht : 1/((level K:ℝ)+2) < 1/((K:ℝ)+2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  rw [Weighted.scale,room,show ((K:ℝ)+1)/((K:ℝ)+1+1) = 1-1/((K:ℝ)+2) by
    field_simp
    ring]
  linarith only [ht]

theorem margin (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z)
    (hr : Region P K ∨ z ≤ Peak.improved P) :
    reference P K z < (1-room (level K))*bulk P z := by
  rcases (bulk_le_one hp hz).eq_or_lt with he|he
  · rw [he,mul_one]
    exact floor_margin _ _ _
  have hc := hr.resolve_right (fun h => he.ne (bulk_high hp hz h))
  obtain ⟨q,hq,x,hx,hh⟩ := bulk_dip hp hz he
  have hi := radii_inside hz hx
  have ht := hc.dip hp hk hq.1 hi.1 hi.2 hz (hh.trans_le he.le)
  rw [hh] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_right (by linarith only [room_bound K])
    (bulk_pos hp hz).le)

/-- The relative error is exactly one part in ten thousand throughout
this range. At larger cutoffs the flat reference itself limits the error. -/
theorem fixed_margin (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 9997) (hz : 0 < z)
    (hr : Region P K ∨ z ≤ Peak.improved P) :
    reference P K z < 0.9999*bulk P z := by
  have hl : level K = 9998 := max_eq_left (show K+1 ≤ 9998 by omega)
  have hm : 1-room (level K) = 0.9999 := by rw [hl]; norm_num [room]
  rw [← hm]
  exact margin hp hk hz hr

theorem region_55 (hp : P ≤ 55) (hk : K ≤ 209) : Region P K := by
  apply Region.of_integer (j := 209) (by decide) hk (by decide)
  omega

theorem region_one (hk : K ≤ 11555) : Region 1 K :=
  Region.of_integer (j := 11555) (by decide) hk (by decide) (by decide)

end Patterns.Density.Barrier
