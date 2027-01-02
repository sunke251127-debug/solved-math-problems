import Patterns.ThreeBitWords

/-!
# Sharpness of the high-score constant at P=1

Choose length j/2+j+4 at odd score j, with integer division.
At each score the limiting rate is strictly above 2/3. A
diagonal sequence approaches 2/3 from above with both score
and weight tending to infinity. No upper estimate is assumed.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Filter Topology

theorem squeeze (K i : ℕ) :
    2/3 < slope (2*(i+K)+1) 1 ∧
    slope (2*(i+K)+1) 1 < 2/3 + 1/((i:ℝ)+1) := by
  rw [at_one]
  push_cast
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) K]

theorem sample (K i : ℕ) :
    ∃ (z : ℝ) (c : Center), (i:ℝ) < z ∧ Position (2*(i+K)+1) 1 c ∧
      c.fits 1 K ∧ 0 < c.row z c.k ∧ 2/3 < -c.gap z / z ∧
      -c.gap z / z < 2/3 + 1/((i:ℝ)+1) := by
  obtain ⟨c,hc⟩ := exists_at (by omega : 1 ≤ 2*(i+K)+1) 1
  have hl := hc.limit (by omega)
  obtain ⟨h₁,h₂⟩ := squeeze K i
  obtain ⟨z,hz,ha,hb⟩ := ((eventually_gt_atTop (i:ℝ)).and
    ((hl.eventually_const_lt h₁).and (hl.eventually_lt_const h₂))).exists
  have hk := hc.2.2.2.1
  exact ⟨z,c,hz,hc,⟨hc.1.ge,by omega⟩,hc.support (lt_of_le_of_lt (by positivity) hz),ha,hb⟩

theorem sharp (K : ℕ) :
    ∃ (z : ℕ → ℝ) (c : ℕ → Center), Tendsto z atTop atTop ∧
      Tendsto (fun i => (c i).k) atTop atTop ∧
      (∀ i, Position (2*(i+K)+1) 1 (c i) ∧ (c i).fits 1 K ∧
        0 < (c i).row (z i) (c i).k ∧ 2/3 < -(c i).gap (z i) / z i) ∧
      Tendsto (fun i => -(c i).gap (z i) / z i) atTop (𝓝 (2/3)) := by
  choose z c h using sample K
  have hz : Tendsto z atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun i => (h i).1.le) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun i => (c i).k) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun i => by
      change i ≤ (c i).k
      have := (h i).2.1.2.2.2.1
      omega) tendsto_id
  refine ⟨z,c,hz,hi,fun i => ⟨(h i).2.1,(h i).2.2.1,(h i).2.2.2.1,(h i).2.2.2.2.1⟩,?_⟩
  have hw : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun i : ℕ => 2/3 + 1/((i:ℝ)+1)) atTop (𝓝 (2/3)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(2:ℝ)/3)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hw)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => (h i).2.2.2.2.1.le) (fun i => (h i).2.2.2.2.2.le)

end Patterns.Weighted.ThreeBit
