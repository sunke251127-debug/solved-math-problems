import Patterns.ThreeBitWords
import Patterns.DimerSignCeiling

/-!
# Least upper bound for one extra length over all weights

Keep p equal to one, allow both splits and all orientations,
and put no upper bound on the score or length. The endpoint
is never attained. At cutoff one, approaching it requires
another limit in the length.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Set Filter Topology

variable {K j : ℕ} {u : ℝ}

def losses (K : ℕ) : Set ℝ :=
  {y | ∃ (c : Center) (z : ℝ), c.p=1 ∧ K ≤ c.k ∧ 0 < z ∧
    0 < c.row z c.k ∧ y=Excess.loss c z}

theorem row_one_limit :
    Tendsto (slope 1) atTop (𝓝 (4/3)) := by
  have ht : Tendsto (fun d : ℕ => 3*((d:ℝ)+2)*(d+3)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun d : ℕ => (d:ℝ)) _ tendsto_natCast_atTop_atTop
    intro d
    have : 0 ≤ (d:ℝ) := by positivity
    nlinarith
  have hh := (tendsto_const_nhds (x:=(4/3:ℝ))).sub
    ((tendsto_const_nhds (x:=(8:ℝ))).div_atTop ht)
  rw [sub_zero] at hh
  exact hh.congr' (Eventually.of_forall fun d => (DimerSign.slope_one d).symm)

theorem slopes_le (hu : u ∈ upperBounds (losses K)) (hj : 1 ≤ j)
    (hk : K ≤ j) (ho : j%2=1) (d : ℕ) : slope j d ≤ u := by
  obtain ⟨c,hc⟩ := exists_at hj d
  apply le_of_tendsto (hc.limit ho)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact hu ⟨c,z,hc.1,hk.trans_eq hc.2.2.2.1.symm,hz,hc.support hz,rfl⟩

theorem cap_lub (K : ℕ) : IsLUB (losses K) (DimerSign.cap K) := by
  constructor
  · rintro _ ⟨c,z,hp,hk,hz,_,rfl⟩
    exact (DimerSign.cap_bound hp hk hz).le
  intro u hu
  change DimerSign.cap K ≤ u
  rw [DimerSign.cap]
  split
  next h =>
    exact le_of_tendsto row_one_limit
      (Eventually.of_forall (slopes_le hu le_rfl h (by decide)))
  next h =>
    exact slopes_le hu (firstOddAtLeast_pos K (by omega)) (le_firstOddAtLeast K)
      (firstOddAtLeast_odd K) (best _)

theorem cap_omitted (K : ℕ) : DimerSign.cap K ∉ losses K := by
  rintro ⟨c,z,hp,hk,hz,_,h⟩
  exact (DimerSign.cap_bound hp hk hz).ne' h

end Patterns.Weighted.ThreeBit
