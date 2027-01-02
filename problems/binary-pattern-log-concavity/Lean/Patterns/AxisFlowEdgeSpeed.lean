import Patterns.AxisFlowSmallShare

/-!
# The excess of the speed above two for a small radius

Keeping the full power p - 2 in the share estimate
makes the bound useful even for quadratic weights.
No estimate on the sign of the saddle loss is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem power_share (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    1-Density.share p x z ≤ 4*z*x^(p-2) := by
  obtain ⟨he,hf⟩ := Density.share_bounds (by omega : 0 < p) hx hu hz
  have hw := monomer_floor (by omega : 1 ≤ p) hx hu
  have hl : 1-Density.share p x z ≤ 1-Density.share p x z^2 := by
    linarith only [mul_nonneg he.le (sub_nonneg.mpr hf.le)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  calc
    _ ≤ (1-Density.share p x z^2)*Density.words p x^2 :=
      mul_le_mul hl (pow_le_pow_left₀ hx.le hw 2) (sq_nonneg _)
        (sub_nonneg.mpr (pow_le_one₀ he.le hf.le))
    _ = 4*z*x^p*Density.share p x z^2 := (thin_identity p hx hz).symm
    _ ≤ 4*z*x^p := mul_le_of_le_one_right (by positivity) (pow_le_one₀ he.le hf.le)
    _ = _ := by rw [mul_assoc (4*z),← pow_add,Nat.sub_add_cancel hp]

theorem edge_speed (hp : 3 ≤ p) (hx : 0 < x) (hu : x ≤ 1/4) (hz : 0 < z)
    (ht : 6*z*(p:ℝ)*x^(p-3) ≤ 1) :
    AxisPressure.speed p z x ≤ 2+3*x := by
  have hh : x < 1 := by linarith only [hu]
  have hn : 0 < p := by omega
  have hg : Density.geom x ≤ 4/3*x := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hh)]
    linarith only [mul_le_mul_of_nonneg_left hu hx.le]
  obtain ⟨he,hf⟩ := Density.share_bounds hn hx hh hz
  have hl := mul_le_of_le_one_left (Density.mean_nonneg hn hx hh) hf.le
  have hm := mul_le_mul_of_nonneg_right (power_share (by omega : 2 ≤ p) hx hh hz)
    (Nat.cast_nonneg (α:=ℝ) p)
  have hs : x^(p-2) = x^(p-3)*x := by
    rw [← pow_succ,show p-3+1=p-2 by omega]
  rw [hs] at hm
  rw [AxisPressure.speed,Density.slope,Density.cost]
  linarith only [hg,hl,Density.mean_le_geom hn hx hh,hm,hf,
    mul_le_mul_of_nonneg_right ht hx.le]

end Patterns.Weighted.AxisFlow
