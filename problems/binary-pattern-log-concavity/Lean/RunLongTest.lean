import Patterns

/-! Boundary checks for the long-row theorem, including both scale
conventions, the original integer definition and the cutoff infimum. -/

namespace Patterns.TwoRun

example : count 1 3 9 0 = 3 ∧ count 1 3 9 1 = 39 ∧ count 1 3 9 2 = 126 := by
  decide +kernel

example : (47:ℝ)/49 < scaled 2 2 9 1 := by
  have h := long_column_bound 1 1 9 1 (by decide) (by decide) (by decide)
  norm_num [column, C] at h ⊢
  exact h

example : coeff 3 37 1 = 423 ∧ coeff 3 37 2 = 19562 ∧ coeff 3 37 3 = 508927 := by
  decide +kernel

example : C 3 2^2 * 3 * (coeff 3 37 1 * coeff 3 37 3) <
    2 * C 3 1 * C 3 3 * coeff 3 37 2^2 :=
  by simpa only [show 2+1=(3:ℕ) by rfl, show 2-1=(1:ℕ) by rfl] using
      long_integer 3 37 2 (by decide) (by decide) (by decide)

example : sInf {x : ℝ | ∃ n k : ℕ, 1+2*2*k*(k+1) ≤ n ∧ 2 ≤ k ∧
    0 < count 2 2 n k ∧ x = scaled 2 2 n k} = cutoff 2 2 :=
  long_cutoff_sInf 1 1 2 (by decide) (by decide)

end Patterns.TwoRun

namespace Patterns.Weighted

private noncomputable def longTestIV (z : ℝ) (hz : 0 ≤ z) (ht : z ≤ 1) : Family :=
  ⟨true,true,1,1,by decide,z,hz,ht⟩

example (z : ℝ) (hz : 0 ≤ z) (ht : z ≤ 1) (scale : Bool) :
    let w := longTestIV z hz ht
    w.longStart 3 = 80 ∧ column w.model (w.correction scale) 3 < w.gap scale 80 3 :=
  ⟨rfl, (longTestIV z hz ht).long_column scale (by change 2 ≤ 1+1; decide) 80 3 (by decide) (by exact le_rfl)⟩

example (w : Family) (hp : 2 ≤ w.a+w.b) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, K ≤ k ∧ w.longStart k ≤ n ∧ x = w.gap true n k} =
      w.best true K := w.long_sInf true hp K hK


private noncomputable def longTestI : Family :=
  ⟨true,false,1,1,by decide,1,zero_le_one,le_rfl⟩

open Filter Topology

-- Both the limit 47/49 and the first correction 1311/343 are explicit.
example : Tendsto (fun n : ℕ => (n:ℝ)*(longTestI.gap false n 1 - 47/49))
    atTop (𝓝 (1311/343)) := by
  have h := longTestI.long_rate (by decide) false 1 (by decide)
  have hc : column longTestI.model (longTestI.correction false) 1 = 47/49 := by
    norm_num [column, gamma, det, mass, scale, Family.model, Family.correction, longTestI]
  have hd : longTestI.slopeFactor false 1 * longTestI.leadingGain (by decide) 1 = 1311/343 := by
    rw [Family.slopeFactor_eq _ _ _ (by decide), hc]
    norm_num [Family.leadingGain, RunProcess.first, RunProcess.drift,
      RunProcess.total_next, RunProcess.total_zero, RunProcess.inc_next, RunProcess.q,
      Family.process, longTestI, Family.model, mass, RunProcess.inc, RunProcess.E, RunProcess.avg,
      Finset.sum_range_succ]
  rwa [hc,hd] at h

end Patterns.Weighted
