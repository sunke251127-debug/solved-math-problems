import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial bounds on the two directional contributions in Section 7.
The units of the left sides are contact cost multiplied by H. -/
namespace Screening.Transition

noncomputable def ydiff (u v a b : ℝ) := u-v+(a-b)/2

noncomputable def inner (H u v a b : ℝ) := a*(H-v)+b*(H-u)

noncomputable def coarse (H u v a b : ℝ) :=
  H^2/2+(ydiff u v a b)^2/2+H*(a+b)/2+a*b/2

noncomputable def fine (H L u v a b : ℝ) :=
  H^2/3+7*H*L/24+(ydiff u v a b)^2+H*(a+b)/2+a*b/2

theorem pair_coarse (H u v a b : ℝ) :
    H*(u+v)-2*u*v+inner H u v a b ≤ coarse H u v a b := by
  unfold coarse ydiff inner
  linarith only [sq_nonneg (2*(u+v)-2*H+a+b)]

theorem two_directions {H L u v a b : ℝ}
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ L) (hb : b ≤ L) :
    H*(u+v)-4*u*v+inner H u v a b ≤ fine H L u v a b := by
  unfold fine ydiff inner
  rcases le_total b a with e|e
  · linarith only [sq_nonneg (2*(u+v)-H+b),sq_nonneg (12*a-5*H),sq_nonneg H,
      mul_le_mul_of_nonneg_right e hu,mul_le_mul_of_nonneg_left ha hH]
  · linarith only [sq_nonneg (2*(u+v)-H+a),sq_nonneg (12*b-5*H),sq_nonneg H,
      mul_le_mul_of_nonneg_right e hv,mul_le_mul_of_nonneg_left hb hH]

theorem one_direction {H L u v a b : ℝ} (hH : 0 ≤ H)
    (na : 0 ≤ a) (nb : 0 ≤ b) (ha : a ≤ L) (hb : b ≤ L) (small : 7*L ≤ 4*H) :
    H*u-u*v+inner H u v a b ≤ fine H L u v a b := by
  have k : 7*H*L-2*a^2-2*b^2-8*a*b+4*H*(a-b) ≥ 0 := by
    have e : 7*a ≤ 4*H := by linarith only [ha,small]
    have f : 7*b ≤ 4*H := by linarith only [hb,small]
    linarith only [mul_le_mul_of_nonneg_right e na,mul_le_mul_of_nonneg_right f nb,
      mul_le_mul_of_nonneg_right f na,mul_le_mul_of_nonneg_left ha hH,
      mul_le_mul_of_nonneg_left hb hH,mul_nonneg hH (na.trans ha)]
  unfold fine ydiff inner
  linarith only [k,sq_nonneg (u+v-H+a+b),sq_nonneg (3*(u-v)-H+a-b)]

theorem charge_fine {H L u v a b : ℝ} (hH : 0 ≤ H) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (bound : u ≤ H) (na : 0 ≤ a) (nb : 0 ≤ b) (ha : a ≤ L) (hb : b ≤ L) :
    max (H*(u+v)-4*u*v) (H*u-u*v)+inner H u v a b ≤ fine H L u v a b := by
  rw [← max_add_add_right]
  refine max_le (two_directions hH hu hv ha hb) ?_
  rcases le_total (7*L) (4*H) with e|e
  · exact one_direction hH na nb ha hb e
  have f : coarse H u v a b ≤ fine H L u v a b := by
    unfold coarse fine
    linarith only [mul_le_mul_of_nonneg_left e hH,sq_nonneg (ydiff u v a b)]
  apply le_trans _ ((pair_coarse H u v a b).trans f)
  linarith only [mul_le_mul_of_nonneg_right bound hv]

theorem large_difference {H L u v a b : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (na : 0 ≤ a) (nb : 0 ≤ b) :
    H*(u-v+a) ≤ coarse H u v a b ∧ H*(u-v+a) ≤ fine H L u v a b := by
  unfold coarse fine ydiff
  constructor
  · linarith only [sq_nonneg (2*(u-v)+a-b-2*H),mul_nonneg na nb]
  · linarith only [sq_nonneg (2*(u-v)+a-b-H),sq_nonneg H,mul_nonneg hH hL,
      mul_nonneg na nb]

end Screening.Transition
