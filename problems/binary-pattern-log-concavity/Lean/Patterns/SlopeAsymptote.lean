import Patterns.SlopeStrict

/-!
# The constant term of the asymptote

The reversed polynomials are continuous at zero. The corrected
reference tends to its least constant upper bound, including
when the reference starts on the constant branch.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Ray Low Filter Topology

variable {P K : ℕ} {x a : ℝ}

def intercept (P j : ℕ) := scale 1 j + rate P j * width P j

theorem rest_continuous (l : ℕ) :
    Continuous (fun x => (rest x l).1) ∧ Continuous (fun x => (rest x l).2) := by
  induction l with
  | zero => exact ⟨continuous_const,continuous_const⟩
  | succ l ih =>
    have hh : Continuous (fun x => odd x l) :=
      continuous_const.add (continuous_id.mul ih.2)
    exact ⟨ih.1.add hh,ih.2.add (ih.1.add hh)⟩

theorem errorAt_continuous (l : ℕ) : ContinuousAt (errorAt l) 0 := by
  have ho : Continuous (fun x => odd x l) :=
    continuous_const.add (continuous_id.mul (rest_continuous l).2)
  have hn := (odd_pos (x:=0) le_rfl l).ne'
  exact ((rest_continuous l).2.continuousAt.div ho.continuousAt hn).mul
    (continuousAt_const.add (continuousAt_const.div ho.continuousAt hn))

theorem final_odd (hp : 1 ≤ P) (K : ℕ) :
    ∀ᶠ z : ℝ in atTop, reference P K z = oddGap (firstOddAtLeast K) (z/(P:ℝ)^2) := by
  obtain ⟨u,_,hu⟩ := far hp K (rate_pos hp _) (scale 1 K)
  filter_upwards [eventually_ge_atTop u] with z hz
  have he := hu z hz
  rw [zero_mul,sub_zero] at he
  exact (min_choice (scale 1 K) (oddGap (firstOddAtLeast K) (z/(P:ℝ)^2))).resolve_left he.ne

theorem corrected_limit (hp : 1 ≤ P) (K : ℕ) :
    Tendsto (fun z : ℝ => reference P K z + rate P (firstOddAtLeast K)*z)
      atTop (𝓝 (intercept P (firstOddAtLeast K))) := by
  let j := firstOddAtLeast K
  have h₁ : 0 < (P:ℝ) := by exact_mod_cast hp
  have h₂ : Tendsto (fun z : ℝ => (P:ℝ)^2/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ho : j%2 = 1 := firstOddAtLeast_odd K
  have he : intercept P j = scale 1 j + 4/((j:ℝ)+2) * errorAt (j/2) 0 := by
    rw [intercept,rate,width,errorAt_zero]
    field_simp
  change Tendsto (fun z : ℝ => reference P K z + rate P j*z) atTop (𝓝 (intercept P j))
  rw [he]
  have h₃ : Tendsto (fun z : ℝ => errorAt (j/2) ((P:ℝ)^2/z)) atTop (𝓝 (errorAt (j/2) 0)) :=
    (errorAt_continuous (j/2)).tendsto.comp h₂
  have h₄ : Tendsto (fun z : ℝ => scale 1 j + 4/((j:ℝ)+2) * errorAt (j/2) ((P:ℝ)^2/z))
      atTop (𝓝 (scale 1 j + 4/((j:ℝ)+2) * errorAt (j/2) 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h₃)
  apply h₄.congr'
  filter_upwards [final_odd hp K,eventually_gt_atTop (0:ℝ)] with z hz hz'
  change _ = reference P K z + rate P j*z
  rw [hz,correct_at ho,error_eq (show 0 < z/(P:ℝ)^2 by positivity),one_div,inv_div]

theorem parallel (hp : 1 ≤ P) (K : ℕ) (hx : 0 ≤ x) :
    reference P K x + rate P (firstOddAtLeast K)*x ≤ intercept P (firstOddAtLeast K) := by
  unfold intercept
  linarith only [upper hp K hx]

theorem parallel_strict (hp : 1 ≤ P) (hj : 1 < firstOddAtLeast K) (hx : 0 ≤ x) :
    reference P K x + rate P (firstOddAtLeast K)*x < intercept P (firstOddAtLeast K) :=
  (corrected_strict hp hj hx (lt_add_one x)).trans_le (parallel hp K (by positivity))

theorem least_intercept (hp : 1 ≤ P) (K : ℕ) :
    IsLeast {a : ℝ | ∀ z : ℝ, 0 ≤ z → reference P K z ≤ a-rate P (firstOddAtLeast K)*z}
      (intercept P (firstOddAtLeast K)) := by
  refine ⟨fun z hz => le_sub_iff_add_le.mpr (parallel hp K hz),?_⟩
  intro a ha
  exact le_of_tendsto (corrected_limit hp K)
    ((eventually_ge_atTop (0:ℝ)).mono fun z hz => le_sub_iff_add_le.mp (ha z hz))

end Patterns.Weighted.Slope
