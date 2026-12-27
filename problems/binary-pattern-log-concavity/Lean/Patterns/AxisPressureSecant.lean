import Patterns.AxisPressureRadius

/-!
# A two-radius necessary condition with no integer scores

The single score step in the finite bound disappears
after division by length. The original comparison value D
remains unchanged, however large the lower score cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Filter Topology Set

variable {Z : ℝ} {m : Model Z} {p K : ℕ} {x y D : ℝ}

theorem Rows.secant (h : Rows m p K D) (hp : 2 ≤ p) (hz : 0 < m.z) (hd : 0 < D)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    D * base p m.z x * (speed p m.z y - speed p m.z x) ≤
      speed p m.z y * (base p m.z y - base p m.z x) := by
  have hu := speed_pos hp hx (hxy.trans hy) hz
  have hv := speed_pos hp (hx.trans hxy) hy hz
  have hx' := score_limit m hp hx (hxy.trans hy) hz
  have hy' := score_limit m hp (hx.trans hxy) hy hz
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := ((hx'.sub hy').sub ht).const_mul (D * base p m.z x)
  have hb := hx'.mul_const (base p m.z y - base p m.z x)
  have he : D * base p m.z x * (1/speed p m.z x - 1/speed p m.z y - 0) -
      (1/speed p m.z x) * (base p m.z y - base p m.z x) ≤ 0 := by
    apply le_of_tendsto (ha.sub hb)
    exact (h.move hp hz hd hx hxy hy).mono fun _ hi => sub_nonpos.mpr hi
  rw [sub_zero,sub_nonpos] at he
  field_simp at he
  linarith only [he]

theorem right_test {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d x)
    (he : f x = 0) (hf : ∀ᶠ y in 𝓝[>] x, f y ≤ 0) : d ≤ 0 := by
  have ht : HasDerivWithinAt f d (Ioi x) x := hd.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi x \ {x} = Ioi x by
      ext y
      simp only [mem_Ioi]
      exact and_iff_left_of_imp fun hy => hy.ne'] at ht
  apply le_of_tendsto ht
  filter_upwards [hf,self_mem_nhdsWithin] with y hy hy'
  rw [slope_def_field,he,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg hy (sub_nonneg.mpr (show x < y from hy').le)

end Patterns.Weighted.AxisPressure
