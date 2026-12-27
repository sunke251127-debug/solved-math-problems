import Patterns.AxisFlowMarkControl

/-!
# The two unit displacements

The two phases have opposite orientations.
After multiplication by this orientation
their linear term is the same.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_phase (d : ArcSide) (hx : 0 < x) (t : ℝ) :
    d.phase x (arcPoint x t)=phaseUnit (d.orient*t) := by
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hh : arcPoint x t = (x:ℂ)*phaseUnit t := rfl
  cases d with
  | before =>
    rw [ArcSide.phase,hh,mul_div_cancel_left₀ _ hx',ArcSide.orient,one_mul]
  | after =>
    have hv : phaseUnit t ≠ 0 := frame_unit_ne _
    rw [ArcSide.phase,hh,ArcSide.orient,neg_one_mul,div_eq_iff (mul_ne_zero hx' hv),
      mul_left_comm (phaseUnit _),← phase_join,neg_add_cancel]
    simp [phaseUnit]

theorem mark_orient (d : ArcSide) (hx : 0 < x) (t : ℝ) :
    MarkControl t ((d.orient:ℂ)*(d.phase x (arcPoint x t)-1)) 1 1 (1/2) := by
  rw [mark_phase d hx]
  cases d with
  | before =>
    rw [ArcSide.orient,Complex.ofReal_one,one_mul,one_mul]
    exact mark_unit _
  | after =>
    rw [ArcSide.orient,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    constructor
    · rw [norm_neg,one_mul,← abs_neg t]
      exact phase_unit_le _
    have hh := (mark_unit (-t)).error
    rw [Complex.ofReal_neg,Complex.ofReal_one,mul_one,mul_neg,neg_sq] at hh
    rw [Complex.ofReal_one,mul_one,show -(phaseUnit (-t)-1)-Complex.I*t =
      -(phaseUnit (-t)-1- -(Complex.I*t)) by ring,norm_neg]
    exact hh

theorem mark_move (d : ArcSide) (hx : 0 < x) (t : ℝ) :
    ‖d.phase x (arcPoint x t)-1‖ ≤ |t| := by
  rw [mark_phase d hx]
  apply (phase_unit_le _).trans
  rw [abs_mul,show |d.orient| = 1 by cases d <;> simp [ArcSide.orient],one_mul]

end Patterns.Weighted.AxisFlow
