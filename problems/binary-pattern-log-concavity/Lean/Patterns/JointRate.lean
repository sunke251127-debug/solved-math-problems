import Patterns.JointUniform
import Patterns.SecondGap

/-!
# The first two corrections as continuous functions at inverse length zero

Subtract the value at u=0, divide by u and iterate. The first two
extended values agree with the moment formulas. The limits hold in
the product filter, with no relation imposed between weight and length.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Eventual Second

variable {z : ℝ}

theorem Fraction.regular_origin (f : Fraction) (h : atPair z 0 f.bot ≠ 0) :
    ∀ᶠ t in 𝓝 z, atPair t 0 f.bot ≠ 0 := by
  simp only [pair_zero] at h ⊢
  exact ((f.bot.coeff 0).continuous_aeval.tendsto z).eventually_ne h

theorem Fraction.rescale (f : Fraction) (h : atPair z 0 f.bot ≠ 0) :
    ∀ᶠ x in around z,
      (x.2:ℝ)*(f.val x.1 (1/x.2) - f.val x.1 0) = f.step.val x.1 (1/x.2) := by
  filter_upwards [f.regular h, tendsto_fst.eventually (f.regular_origin h),
    tendsto_snd.eventually (eventually_gt_atTop (0:ℕ))] with x hx hx' hn
  rw [f.sub hx' hx,← mul_assoc,mul_one_div,div_self (by positivity : (x.2:ℝ) ≠ 0),one_mul]

theorem constant_weight (z : ℝ) : Tendsto (fun n : ℕ => (z,n)) atTop (around z) :=
  tendsto_const_nhds.prodMk tendsto_id

variable (c : Center)

theorem first_exact (hz : 0 < z) :
    ∀ᶠ x in around z,
      (x.2:ℝ)*(trial c x.1 x.2 - (quotient c).val x.1 0) =
        (quotient c).step.val x.1 (1/x.2) := by
  filter_upwards [supported c hz,(quotient c).rescale (quotient_origin c hz.le)] with x hx hs
  rw [← hx.2,hs]

theorem first_joint (hz : 0 < z) :
    Tendsto (fun x : ℝ × ℕ => (x.2:ℝ)*(trial c x.1 x.2 - (quotient c).val x.1 0))
      (around z) (𝓝 ((quotient c).step.val z 0)) := by
  apply ((quotient c).step.joint ((quotient c).step_nonzero (quotient_origin c hz.le))).congr'
  exact (first_exact c hz).mono fun _ h => h.symm

theorem first_value (hz : 0 < z) :
    let w := c.atWeight z hz.le
    let g := column w.model (w.correction false) c.k
    (quotient c).step.val z 0 = ((c.k:ℝ)+1-g)*bend w c.k := by
  have h := (first_joint c hz).comp (constant_weight z)
  simp only [Function.comp_def, quotient_limit c hz.le] at h
  exact tendsto_nhds_unique h (gap_first (c.atWeight z hz.le) c.k c.hk)

theorem second_exact (hz : 0 < z) :
    ∀ᶠ x in around z,
      (x.2:ℝ)*(x.2*(trial c x.1 x.2 - (quotient c).val x.1 0) -
        (quotient c).step.val x.1 0) = (quotient c).step.step.val x.1 (1/x.2) := by
  have h := (quotient c).step_nonzero (quotient_origin c hz.le)
  filter_upwards [first_exact c hz,(quotient c).step.rescale h] with x hx hs
  rw [hx,hs]

theorem second_joint (hz : 0 < z) :
    Tendsto (fun x : ℝ × ℕ => (x.2:ℝ)*(x.2*(trial c x.1 x.2 - (quotient c).val x.1 0) -
      (quotient c).step.val x.1 0)) (around z) (𝓝 ((quotient c).step.step.val z 0)) := by
  have h := (quotient c).step_nonzero (quotient_origin c hz.le)
  apply ((quotient c).step.step.joint ((quotient c).step.step_nonzero h)).congr'
  exact (second_exact c hz).mono fun _ h => h.symm

theorem second_value (hz : 0 < z) :
    let w := c.atWeight z hz.le
    let g := column w.model (w.correction false) c.k
    (quotient c).step.step.val z 0 = ((c.k:ℝ)+1-g)*coefficient w c.k := by
  have h := (second_joint c hz).comp (constant_weight z)
  simp only [Function.comp_def, quotient_limit c hz.le, first_value c hz] at h
  exact tendsto_nhds_unique h (gap_second (c.atWeight z hz.le) c.k c.hk)

end Patterns.Weighted.Joint
