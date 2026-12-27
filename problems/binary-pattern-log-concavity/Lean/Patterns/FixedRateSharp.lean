import Patterns.FixedRateHalf
import Patterns.PermanentLine

/-!
# The sharp normalized bound at cutoffs four and five

The same least upper bound holds after any finite score
cutoff K. The extremizing centers can use either run split
or any of the intervening splits.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Filter Topology Set

variable {P K k : ℕ}

def values (P K : ℕ) : Set ℝ :=
  {u | ∃ c : Center, c.fits P K ∧ 0 < c.row 0 c.k ∧ u=normalized c}

theorem test_mem (hp : P ≤ 5) (hk : 4 ≤ k) (hK : K ≤ k) :
    test k ∈ values P K := by
  obtain ⟨c,_,_,ha,hb,_,he,hs,hn⟩ := witness hk (show 0+5=5 by decide)
  refine ⟨c,⟨?_,hK.trans_eq he.symm⟩,?_,hn.symm⟩
  · rw [Center.p,ha,hb]
    exact hp
  rw [Permanent.fixed hs.center.1.bound le_rfl]
  exact hs.center.1.pos

theorem half_lub (hp : 4 ≤ P) (hp' : P ≤ 5) (K : ℕ) :
    IsLUB (values P K) (1/2) := by
  constructor
  · rintro _ ⟨c,h,_,rfl⟩
    exact (half_all (hp.trans h.1)).le
  intro u hu
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    intro k
    exact le_add_of_nonneg_right zero_le_one
  have hh := (tendsto_const_nhds (x:=(1/2:ℝ))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop ht)
  rw [sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop K] with k hk hK
  exact (test_lower k).le.trans (hu (test_mem hp' hk hK))

theorem half_omitted (hp : 4 ≤ P) (K : ℕ) : 1/2 ∉ values P K := by
  rintro ⟨c,h,_,he⟩
  exact (half_all (hp.trans h.1)).ne' he

end Patterns.Weighted.FixedRate
