import Patterns.FifthSequence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict decrease in the activity at every length from thirteen on

Collect each count in the activity variable. The derivative of
the neighbor product divided by the squared center has a positive
denominator. After the shift x = 1 + y its numerator has only
positive nonzero coefficients, including the constant one.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set

private def cubic (b c d z : ℝ) := b + 2*c*z + 3*d*z^2

private theorem diff {f : ℝ → ℝ} (a b c d : ℝ) (z : ℝ)
    (h : ∀ u, f u = a+b*u+c*u^2+d*u^3) :
    HasDerivAt f (cubic b c d z) z := by
  have hd := (((hasDerivAt_const z a).add ((hasDerivAt_id' z).const_mul b)).add
    (((hasDerivAt_id' z).pow 2).const_mul c)).add (((hasDerivAt_id' z).pow 3).const_mul d)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall h)).congr_deriv
    (by unfold cubic; norm_num; ring)

private def dA (x : ℝ) := cubic
  (12*x^5 + 300*x^4 + 3000*x^3 + 15000*x^2 + 37488*x + 37440)
  (x^5 + 30*x^4 + 355*x^3 + 2070*x^2 + 5944*x + 6720) 0

private def dB (x : ℝ) := cubic
  (32*x^6 + 576*x^5 + 4400*x^4 + 18240*x^3 + 43088*x^2 + 54624*x + 28800)
  (6*x^6 + 144*x^5 + 1410*x^4 + 7200*x^3 + 20184*x^2 + 29376*x + 17280) 0

private def dC (x : ℝ) := cubic
  (80*x^7 + 560*x^6 + 2240*x^5 + 5600*x^4 + 8120*x^3 + 6440*x^2 + 2160*x)
  (24*x^7 + 336*x^6 + 1932*x^5 + 5880*x^4 + 9996*x^3 + 8904*x^2 + 3168*x)
  (x^7 + 21*x^6 + 175*x^5 + 735*x^4 + 1624*x^3 + 1764*x^2 + 720*x)

private theorem left_deriv (x z : ℝ) : HasDerivAt (left x) (dA x z) z := by
  unfold dA
  apply diff (left x 0)
  intro u
  unfold left
  ring

private theorem center_deriv (x z : ℝ) : HasDerivAt (center x) (dB x z) z := by
  unfold dB
  apply diff (center x 0)
  intro u
  unfold center
  ring

private theorem right_deriv (x z : ℝ) : HasDerivAt (right x) (dC x z) z := by
  unfold dC
  apply diff (right x 0)
  intro u
  unfold right
  ring

private def numerator (x z : ℝ) :=
  (dA x z * right x z + left x z * dC x z) * center x z -
    2 * left x z * right x z * dB x z

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
private theorem numerator_pos {x z : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) :
    0 < numerator x z := by
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  unfold numerator dA dB dC left right center cubic
  ring_nf
  positivity

theorem G_deriv {x : ℕ} (hx : 1 ≤ x) {z : ℝ} (hz : 0 ≤ z) :
    ∃ d : ℝ, HasDerivAt (fun w => G w x) d z ∧ d < 0 := by
  have hp := center_pos hz x
  have hh := ((left_deriv x z).mul (right_deriv x z)).div
    ((center_deriv x z).pow 2) (by simpa using pow_ne_zero 2 hp.ne')
  have h := (((hh.const_mul (6/7)).const_sub 1).const_mul 6)
  refine ⟨-((36/7)*numerator x z / (center x z)^3),?_,?_⟩
  · apply h.congr_deriv
    unfold numerator
    norm_num
    field_simp
    ring
  have ha := numerator_pos (x:=(x:ℝ)) (by exact_mod_cast hx) hz
  exact neg_neg_of_pos (by positivity)

theorem G_anti {x : ℕ} (hx : 1 ≤ x) : StrictAntiOn (fun z => G z x) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro z hz
    obtain ⟨d,hd,_⟩ := G_deriv hx hz
    exact hd.continuousAt.continuousWithinAt
  intro z hz
  obtain ⟨d,hd,hn⟩ := G_deriv hx (interior_subset hz)
  rwa [hd.deriv]

end Patterns.Weighted.Fifth.Steps
