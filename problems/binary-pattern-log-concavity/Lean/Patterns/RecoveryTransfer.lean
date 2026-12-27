import Patterns.RecoveryEscape

/-!
# Transfer from the analytic high-score estimate

The estimate below is an explicit input. Its single exceptional
constant is 2/3 when P=1. Under j≤P the case P=1 forces j=1,
so there is still strict separation from the reference rate.
The bounded score classification requires no such input.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint LocalAxis Filter Set Topology

variable {P K : ℕ}

def edge (P : ℕ) : ℝ := if P=1 then 2/3 else 0

def Estimate (P K : ℕ) :=
  ∀ (z : ℕ → ℝ) (c : ℕ → Center), Tendsto z atTop atTop →
    Tendsto (fun i => (c i).k) atTop atTop →
    (∀ i, (c i).fits P K ∧ 0 < (c i).row (z i) (c i).k) →
    ∀ a : ℝ, edge P < a → ∀ᶠ i in atTop, -(c i).gap (z i) / z i < a

theorem edge_lt (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    edge P < Ray.rate P (firstOddAtLeast K) := by
  by_cases h : P=1
  · have hi : firstOddAtLeast K = P := by
      have h₁ := firstOddAtLeast_pos K hk
      omega
    rw [hi,h]
    norm_num [edge,Ray.rate]
  rw [edge,if_neg h]
  exact Ray.rate_pos hp _

theorem no_escape (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (hs : Estimate P K) :
    ¬ Escape P K := by
  rintro ⟨z,c,hz,hi,he⟩
  let j := firstOddAtLeast K
  obtain ⟨a,ha,hr⟩ := exists_between (edge_lt hp hk hj)
  have hl := hs z c hz hi (fun i => ⟨(he i).1,(he i).2.1⟩) a ha
  have ht : Tendsto (fun i => Slope.intercept P j/z i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hz
  obtain ⟨i,h₁,h₂,h₃⟩ := (hl.and ((ht.eventually_lt_const (sub_pos.mpr hr)).and
    (hz.eventually (eventually_gt_atTop (0:ℝ))))).exists
  have h₄ := Slope.parallel hp K h₃.le
  change reference P K (z i) + Ray.rate P j*z i ≤ Slope.intercept P j at h₄
  change Slope.intercept P j/z i < Ray.rate P j-a at h₂
  linarith only [(div_lt_iff₀ h₃).mp h₁,(div_lt_iff₀ h₃).mp h₂,h₄,(he i).2.2]

theorem strict_of_estimate (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Estimate P K) :
    StrictTail P K ↔ Good P K :=
  (strict_tail_iff hp hk).trans ⟨And.left,fun hg => ⟨hg,no_escape hp hk hg.1 hs⟩⟩

theorem valid_of_estimate (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Estimate P K) :
    (∀ᶠ z : ℝ in atTop, z ∈ valid P K) ↔ Good P K := by
  refine ⟨fun hv => ?_,fun hg => valid_of_strict hp hk ((strict_of_estimate hp hk hs).mpr hg)⟩
  apply Slope.necessary hp hk
  rintro ⟨u,hu⟩
  obtain ⟨_,hx,he⟩ := (hv.and (eventually_gt_atTop u)).exists
  exact he.not_ge (hu hx)

theorem table_of_estimate (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Estimate P K) :
    (∃ N, Table P K N univ) ↔ DetectsBoth P K := by
  rw [global_iff hp hk]
  exact and_iff_left (valid_of_estimate hp hk hs).mpr

end Patterns.Weighted.Recovery
