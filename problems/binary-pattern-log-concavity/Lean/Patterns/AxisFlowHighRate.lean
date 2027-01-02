import Patterns.AxisFlowHighIncrement

/-!
# The first odd iterate and the activity exponent

The bound on the product of the exponent and
the normalized loss selects a narrow range for
the mean number of single steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_iterate (hy : y ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (he : 1-y=4*t*y)
    (hu : upper j y ≤ 1/1000) (hf : (j:ℝ)*upper j y ≤ (j:ℝ)*lower j y+1/100000) :
    ((j:ℝ)+1)*upper j y ≤ ((j:ℝ)+1)/Real.sqrt t/2+1/500 := by
  have hh : lower j y^2 ≤ y := by
    linarith only [paired hy j,mul_nonneg (lower_mem hy j).1 (width_nonneg hy j)]
  have hs : 2*Real.sqrt t*lower j y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le]
    linarith only [mul_le_mul_of_nonneg_left hh ht.le,he,hy.1]
  have hg : (j:ℝ)*lower j y ≤ ((j:ℝ)+1)/Real.sqrt t/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (Real.sqrt_pos.mpr ht)]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j)]
  linarith only [hg,hf,hu]

theorem FarCandidate.rate_upper (h : FarCandidate P K c z x b) :
    farRate P K z ≤ 123/50*(P:ℝ) := by
  obtain ⟨ha,_,ht⟩ := h.load_data
  have hp : (18:ℝ) ≤ P := by exact_mod_cast h.region.1
  linarith only [mul_le_mul_of_nonneg_left ha.le (show 0 ≤ farRate P K z by
    linarith only [h.rate]),ht,hp]

theorem FarCandidate.iterate_upper (h : FarCandidate P K c z x b) :
    ((firstOddAtLeast K:ℝ)+1)*upper (firstOddAtLeast K) (coord P z) ≤
      123/100*(P:ℝ)+1/500 := by
  have hp := le_trans (by decide : 1 ≤ 18) h.region.1
  have ht := h.region.2.2.1
  have hh : 0 < z/(P:ℝ)^2 := by linarith only [ht]
  have hy := coord_mem hp h.data.weight.le
  obtain ⟨he,hf⟩ := remote_coordinate hp h.data.weight.le ht
  obtain ⟨hu,hg⟩ := remote_upper hy he (h.fits.1.trans h.data.small)
    (h.cutoff.trans (le_firstOddAtLeast K)) h.first.le
  have hv := h.rate_upper
  unfold farRate at hv
  linarith only [hv,high_iterate hy hh hf hu hg]

end Patterns.Weighted.AxisFlow
