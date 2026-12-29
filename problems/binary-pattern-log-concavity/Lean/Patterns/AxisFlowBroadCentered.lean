import Patterns.AxisFlowBroadGeo

/-!
# Uniform estimates for a centered factor

A common interface for the finite and geometric
steps records the displacement, cubic error and
the better error after taking real parts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

structure BroadCentered (X : ℂ) (d v : ℝ) : Prop where
  nonneg : 0 ≤ v
  small : v ≤ d^2
  norm : ‖X‖ ≤ 1
  diff : ‖X-1‖ ≤ v/2
  cubic : ‖X-1+↑(v/2:ℝ)‖ ≤ d*v
  real : |(X-1+↑(v/2:ℝ)).re| ≤ 2*d^2*v

theorem broad_geometric (hx : 0 < x) (hh : x < 1) (hw : 1+Density.geom x ≤ (m:ℝ))
    (ht : 0 ≤ t) : BroadCentered (phaseGeo x t) ((m:ℝ)*t) (t^2*phaseVar x) := by
  obtain ⟨hn,hf⟩ := phase_geo_control hx hh t
  refine ⟨mul_nonneg (sq_nonneg t) (outer_var_pos hx hh).le,?_,hn,hf,
    bell_free hx hh hw ht,broad_geo_real hx hh hw ht⟩
  linarith only [mul_le_mul_of_nonneg_left (broad_free hx hh hw) (sq_nonneg t)]

theorem broad_truncated (hp : 0 < p) (hx : 0 < x) (hh : x < 1)
    (hw : 1+Density.geom x ≤ (m:ℝ)) (hm : p ≤ m) (ht : 0 ≤ t) :
    BroadCentered (phaseShort p x t) ((m:ℝ)*t) (t^2*Density.variance p x) := by
  obtain ⟨hn,hf⟩ := phase_short_control hp hx hh t
  have hv := mul_nonneg (sq_nonneg t) (Density.variance_nonneg hp hx hh)
  refine ⟨hv,?_,hn,hf,broad_tile hp hx hh hm ht,?_⟩
  · have hu := (tiny_variance hp hx hh).trans (broad_free hx hh hw)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  linarith only [broad_tile_real hp hx hh hm ht,mul_nonneg (sq_nonneg ((m:ℝ)*t)) hv]

end Patterns.Weighted.AxisFlow
