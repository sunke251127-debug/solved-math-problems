import Patterns.AxisFlowGeoMoment
import Patterns.AxisFlowGeoPath

/-!
# Evaluation of the cost distribution at a geometric weight

A prescribed initial shift contributes a power of the
radius. The remaining factor is the full path mass,
evaluated without any binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Finset PathSpectrum Polynomial

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem words_sum (_hq : 0 < q) (hu : q < 1) (p a : ℕ) :
    (∑ j ∈ range p, q^(a+j+1)) = q^a*words p q := by
  have h (i : ℕ) : (∑ j ∈ range i, q^(a+j+1))*(1-q) = q^a*(q*(1-q^i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ,pow_add,pow_succ q i]
      ring
  rw [words,← mul_div_assoc,eq_div_iff (sub_pos.mpr hu).ne']
  exact h p

theorem cost_eval (m : Model Z) (hb : m.boundary=0) (hp : 0 < p)
    (hq : 0 < q) (hu : q < 1) (i a : ℕ) :
    costSum m p i a (geometric q) = q^a*indexMass p m.z i q := by
  induction i using Nat.twoStepInduction generalizing a with
  | zero =>
    change q^a = _
    simp [indexMass,path]
  | one =>
    rw [cost_one,hb,zero_mul,add_zero]
    simp only [geometric,words_sum hq hu,indexMass,path,pow_one,eval_one,mul_one]
  | more i ih ih' =>
    rw [cost_pair,index_recur hp hq hu]
    simp only [ih,ih',← sum_mul,words_sum hq hu]
    rw [pow_add]
    ring

theorem cost_band (m : Model Z) (hb : m.boundary=0) (hp : 0 < p) (i : ℕ) :
    InBand p i (momentAt (costSum m p i 0) 0) := by
  apply (index_band hp m.hz i).same
  intro q hq hu
  rw [moment_zero,cost_eval m hb hp hq hu,pow_zero,one_mul]

end Patterns.Weighted.AxisFlow
