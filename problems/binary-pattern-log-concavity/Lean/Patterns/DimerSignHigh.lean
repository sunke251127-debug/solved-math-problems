import Patterns.DimerSignPeak
import Patterns.ExcessCut

/-!
# Uniform high-score bounds without a length condition

The loss is bounded above for every positive weight by each
of two estimates. If the excess diverges, even a positive
constant smaller than the two limiting peaks is sufficient.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis Filter Topology

variable {c : ℕ → Center} {k : ℕ → ℕ} {z : ℕ → ℝ} {e : Bool} {u : ℝ}

theorem tiny (hk : Tendsto k atTop atTop) (u v : ℝ) (hv : 0 ≤ v) :
    Tendsto (fun i => u/((k i:ℝ)+v)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => (k i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (f:=fun i => (k i:ℝ)) (fun _ => le_add_of_nonneg_right hv) hh)

theorem uniform (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (he : ∀ i, Excess.edge (c i)=e)
    (hu : HermiteRate.peak e < u) :
    ∀ᶠ i in atTop, ∀ z : ℝ, 0 < z → Excess.loss (c i) z < u := by
  have ht := (tiny hk 4 1 (by norm_num)).eventually_lt_const (sub_pos.mpr hu)
  filter_upwards [ht] with i hi z hz
  exact (peak_bound (hp i) hz (he i)).trans (by linarith)

theorem growing (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hm : Tendsto (fun i => Excess.excess (c i)) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hu : 0 < u) :
    ∀ᶠ i in atTop, ∀ z : ℝ, 0 < z → Excess.loss (c i) z < u := by
  have ht := (tiny hk 4 1 (by norm_num)).add (tiny hm 8 4 (by norm_num))
  filter_upwards [ht.eventually_lt_const (show 0+0 < u by simpa)] with i hi z hz
  exact (bound (hp i) hz).trans hi

theorem near_peak (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, Excess.edge (c i)=e)
    (hl : Tendsto (fun i => Excess.loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e))) :
    ∀ᶠ i in atTop, HermiteRate.special e (Excess.excess (c i)) := by
  obtain ⟨a,ha,hb⟩ := exists_between (HermiteRate.gap e).2
  have ht := (tiny hk 4 1 (by norm_num)).eventually_lt_const (sub_pos.mpr ha)
  filter_upwards [ht,hl.eventually_const_lt hb] with i hi hh
  by_contra hs
  have hu := second_bound (hp i) (hz i) (he i) hs
  linarith

end Patterns.Weighted.DimerSign
