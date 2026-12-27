import Patterns.AxisFlowGeoLaw

/-!
# A pair of single slots or a single double slot

The conditional proportion of two singles is computed
after inserting the geometric weight. It includes both
extreme cases without division by the activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

def displacement (p : ℕ) (q : ℝ) := (p:ℝ)/2-(1+mean p q)
def blockMass (p : ℕ) (z q : ℝ) := words p q^2+z*q^p
def blockPart (p : ℕ) (z q : ℝ) := words p q^2/blockMass p z q
def blockMean (p : ℕ) (z q : ℝ) := (p:ℝ)-2*blockPart p z q*displacement p q
def blockVar (p : ℕ) (z q : ℝ) :=
  2*blockPart p z q*variance p q+
    4*blockPart p z q*(1-blockPart p z q)*displacement p q^2

theorem blockMass_pos (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 < q) (hu : q < 1) :
    0 < blockMass p z q :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (words_pos hp hq hu)) (by positivity)

theorem blockPart_range (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 < q) (hu : q < 1) :
    0 ≤ blockPart p z q ∧ blockPart p z q ≤ 1 := by
  have hb := blockMass_pos hp hz hq hu
  rw [blockPart]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hb,one_mul,blockMass]
  exact le_add_of_nonneg_right (by positivity)

theorem blockMass_deriv (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 < q) (hu : q < 1) :
    HasDerivAt (blockMass p z) (blockMean p z q*blockMass p z q/q) q := by
  have hb := blockMass_pos hp hz hq hu
  convert ((words_deriv hp hq hu).pow 2).add ((pow_deriv hp hq).const_mul z) using 1
  simp only [blockMean,blockPart,displacement,Pi.add_apply,Pi.pow_apply]
  push_cast
  field_simp
  unfold blockMass
  ring

theorem blockPart_deriv (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 < q) (hu : q < 1) :
    HasDerivAt (blockPart p z)
      (-2*displacement p q*blockPart p z q*(1-blockPart p z q)/q) q := by
  have hb := blockMass_pos hp hz hq hu
  convert ((words_deriv hp hq hu).pow 2).div (blockMass_deriv hp hz hq hu) hb.ne' using 1
  simp only [blockMean,blockPart,displacement,Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem block_law (hp : 0 < p) (hz : 0 ≤ z) :
    GeoLaw (blockMass p z) (blockMean p z) (blockVar p z) := by
  refine ⟨fun {_} hq hu => blockMass_pos hp hz hq hu,fun {_} hq hu => blockMass_deriv hp hz hq hu,?_⟩
  intro q hq hu
  have hd := ((mean_deriv hp hq hu).const_add 1).const_sub ((p:ℝ)/2)
  convert (((blockPart_deriv hp hz hq hu).const_mul 2).mul hd).const_sub (p:ℝ) using 1
  simp only [blockVar,displacement,Pi.mul_apply]
  ring

end Patterns.Weighted.AxisFlow
