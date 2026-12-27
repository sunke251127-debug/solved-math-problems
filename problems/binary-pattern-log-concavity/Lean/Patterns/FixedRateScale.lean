import Patterns.FixedRateRealize
import Patterns.ParityLimit

/-!
# Rounding the slack in a rectangular product

Fix x>0 and take d to be the integer part of tx. Each of
the p factors tends to 1+1/x. The integer substitution uses
the same rounding lemma as the two-word construction.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Ratio Filter Topology

variable {x : ℝ}

def slack (x : ℝ) (t : ℕ) := Parity.lengthAt x t

theorem rescaled (hx : 0 < x) (a : ℝ) :
    Tendsto (fun t : ℕ => ((slack x t:ℝ)+a)/t) atTop (𝓝 x) := by
  have ht : Tendsto (fun t : ℕ => a/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [slack,add_div,add_zero] using (Parity.length_ratio hx).add ht

theorem step_limit (hx : 0 < x) (i : ℕ) :
    Tendsto (fun t : ℕ => step ((slack x t:ℝ)+1+i) t) atTop (𝓝 (1+1/x)) := by
  have hs := rescaled hx (1+i)
  apply (tendsto_const_nhds.add (tendsto_const_nhds.div hs hx.ne')).congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  change 1 + 1 / (((slack x t:ℝ)+(1+i))/t) = step ((slack x t:ℝ)+1+i) t
  rw [step,← add_assoc]
  field_simp <;> ring

theorem block_limit (hx : 0 < x) (p : ℕ) :
    Tendsto (fun t : ℕ => Ratio.block ((slack x t:ℝ)+1) t p) atTop (𝓝 ((1+1/x)^p)) := by
  induction p with
  | zero => simp only [Ratio.block,pow_zero]; exact tendsto_const_nhds
  | succ p ih =>
    rw [pow_succ]
    exact ih.mul (step_limit hx p)

theorem spread_limit (hx : 0 < x) (p : ℕ) :
    Tendsto (fun t : ℕ => spread (Ratio.block ((slack x t:ℝ)+1) t p))
      atTop (𝓝 (spread ((1+1/x)^p))) := by
  have ht := block_limit hx p
  exact (ht.add (tendsto_const_nhds.div ht (by positivity))).sub tendsto_const_nhds

end Patterns.Weighted.FixedRate
