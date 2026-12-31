import Patterns.AxisFlowSpareRetain

/-!
# The residual determinant after deleting doubles

At the smallest score there is one double and a boundary estimate with factor fourteen. Two or more doubles supply enough placements for the ordinary factor ten.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem residual (ha : ApartRows m p) (hp : 4 ≤ p) (hb : m.boundary ≤ 1)
    (hj : j ≤ 1) (hk : 4 ≤ k) (hw : k ≤ j+1+2*b) (c n : ℕ) :
    -(5*((b:ℝ)+1)^2*m.z*ordinary m p c j n^2) ≤ 56*((k:ℝ)+1)*det m p c j n := by
  have hz := mul_nonneg m.hz (sq_nonneg (ordinary m p c j n))
  rcases lt_or_ge b 2 with h|h
  · have he : j=1 := by omega
    have he' : k=4 := by omega
    have he'' : b=1 := by omega
    subst j k b
    norm_num
    linarith only [ha.two_slots c n,
      mul_le_mul_of_nonneg_left (penalty_bound hp hb c n) m.hz,
      sq_nonneg (m.z*lastDouble p c n)]
  have hj' : -(m.z*ordinary m p c j n^2) ≤ 10*det m p c j n := by
    have hl : -(m.z*ordinary m p c j n^2) ≤ factor p*det m p c j n := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact ha.replace_one (by omega) _ _
      · exact ha.replace_two (by omega) _ _
    have ht : (4:ℝ) ≤ p := by exact_mod_cast hp
    rcases le_or_gt 0 (det m p c j n) with hd|hd
    · linarith only [hd,hz]
    have hf : 10 ≤ factor p := by unfold factor; linarith only [ht]
    linarith only [hl,mul_le_mul_of_nonpos_right hf hd.le]
  have hu : (k:ℝ) ≤ 2*b+2 := by exact_mod_cast (show k ≤ 2*b+2 by omega)
  have hv : (2:ℝ) ≤ b := by exact_mod_cast h
  have hm : 56*((k:ℝ)+1) ≤ 50*((b:ℝ)+1)^2 := by
    linarith only [hu,hv,sq_nonneg ((b:ℝ)-2)]
  linarith only [mul_le_mul_of_nonneg_right hm hz,
    mul_le_mul_of_nonneg_left hj' (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem center (m : Model Z) (hp : 4 ≤ p) (hd : 1 ≤ b) (c j n : ℕ) :
    (m.z+5)*((b:ℝ)+1)*m.z^b*ordinary m p (c+2*b) j (n-b*p) ≤
      m.z*tiles m p c (j+1+2*b) n := by
  have hv : (1:ℝ) ≤ b := by exact_mod_cast hd
  have hw : (m.z+5)*((b:ℝ)+1) ≤ m.z+b*(m.z+10) := by linarith only [hv]
  apply le_trans _ (retain m hp c b j n)
  linarith only [mul_le_mul_of_nonneg_right hw
    (mul_nonneg (pow_nonneg m.hz b) (ordinary_nn m p (c+2*b) j (n-b*p)))]

end Spare

end Patterns.Weighted.AxisFlow
