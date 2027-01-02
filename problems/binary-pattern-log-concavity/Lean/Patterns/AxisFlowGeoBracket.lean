import Patterns.AxisFlowGeoSteps

/-!
# A bracket on the loss of mean under a geometric tilt

The displacement is measured from the midpoint
of the full set of single costs. The normalization
divides the displacement by the width p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

theorem block_bracket (hq : 0 < q) (hu : q < 1) (hp : 1 ≤ p) :
    bigNum p (geomScale q) ≤ blockScale p q*bigDen p (geomScale q) ∧
    blockScale p q*(3*geomScale q) ≤ smallNum p (geomScale q) := by
  induction p,hp using Nat.le_induction with
  | base =>
    simp only [blockScale,smallNum,bigNum,Nat.cast_one,pow_one,one_mul]
    constructor <;> exact le_of_eq (by ring)
  | succ p hp ih =>
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    have he := block_next hp hq hu
    have ht := scale_above hq hu
    have hx := block_pos hp hq hu
    have hh : (p:ℝ)=1 ∨ 2 ≤ (p:ℝ) := by exact_mod_cast (by omega : p=1 ∨ 2 ≤ p)
    rw [Nat.cast_succ]
    exact ⟨block_lower_step hp' hh ht hx he ih.1,block_upper_step hp' ht hx he ih.2⟩

def midLoss (p : ℕ) (q : ℝ) := (blockScale p q-geomScale q)/(2*p)
def timeScale (p : ℕ) (q : ℝ) := geomScale q/(2*p)

theorem geomScale_eq (hu : q < 1) : geomScale q = 1+2*geom q := by
  have := sub_pos.mpr hu
  unfold geomScale geom
  field_simp
  ring

theorem midLoss_eq (hp : 0 < p) (hq : 0 < q) (hu : q < 1) :
    (p:ℝ)*midLoss p q = ((p:ℝ)-1)/2-mean p q := by
  rw [midLoss,blockScale,geomScale_eq (pow_lt_one₀ hq.le hu hp.ne'),geomScale_eq hu,mean]
  field_simp
  ring

theorem timeScale_eq (hp : 0 < p) (hu : q < 1) :
    timeScale p q + 1/(p:ℝ)/2 = 1/((1-q)*p) := by
  have := sub_pos.mpr hu
  rw [timeScale,geomScale]
  field_simp
  ring

theorem scale_variance (hp : 0 < p) (hq : 0 < q) (hu : q < 1) :
    variance p q / (p:ℝ)^2 = 1/4-(1/(p:ℝ))^2/4-
      midLoss p q^2-2*timeScale p q*midLoss p q := by
  rw [timeScale,midLoss,blockScale,geomScale_eq (pow_lt_one₀ hq.le hu hp.ne'),
    geomScale_eq hu,variance]
  field_simp
  ring

end Patterns.Weighted.AxisFlow
