import Patterns.AxisFlowMarkRemainder

/-!
# A first order estimate for a complex mark

Record the size of the mark and the quadratic
error at the same time. A factor equal to one
at the origin can be handled by its first order
modulus of continuity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

structure MarkControl (t : ℝ) (X : ℂ) (v g q : ℝ) : Prop where
  size : ‖X‖ ≤ g*|t|
  error : ‖X-Complex.I*t*v‖ ≤ q*t^2

theorem MarkControl.add (h : MarkControl t X v g q) (h' : MarkControl t Y w l e) :
    MarkControl t (X+Y) (v+w) (g+l) (q+e) := by
  constructor
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.size h'.size)
  rw [Complex.ofReal_add,mul_add,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.error h'.error)

theorem MarkControl.scale (h : MarkControl t X v g q) (y : ℝ) :
    MarkControl t (↑y*X) (y*v) (|y| * g) (|y| * q) := by
  constructor
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.size (abs_nonneg _)
  rw [Complex.ofReal_mul,mul_left_comm (Complex.I*t) (y:ℂ),← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_assoc |y|]
  exact mul_le_mul_of_nonneg_left h.error (abs_nonneg _)

theorem MarkControl.factor (h : MarkControl t X v g q)
    (hy : ‖Y‖ ≤ l) (hd : 0 ≤ e) (hw : ‖Y-1‖ ≤ e*|t|) :
    MarkControl t (Y*X) v (l*g) (q+e*g) := by
  constructor
  · rw [norm_mul,mul_assoc]
    exact mul_le_mul hy h.size (norm_nonneg _) ((norm_nonneg _).trans hy)
  have hh := norm_add_le (X-Complex.I*t*v) ((Y-1)*X)
  rw [show X-Complex.I*t*v+(Y-1)*X=Y*X-Complex.I*t*v by ring,norm_mul] at hh
  apply hh.trans
  rw [add_mul]
  apply add_le_add h.error
  exact (mul_le_mul hw h.size (norm_nonneg _) (by positivity)).trans_eq (by
    rw [show e*|t| * (g*|t|) = e*g*|t|^2 by ring,sq_abs])

theorem MarkControl.relax (h : MarkControl t X v g q) (hg : g ≤ l) (hq : q ≤ e) :
    MarkControl t X v l e :=
  ⟨h.size.trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _)),
    h.error.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))⟩

theorem mark_unit (t : ℝ) : MarkControl t (phaseUnit t-1) 1 1 (1/2) := by
  constructor
  · simpa only [one_mul] using phase_unit_le t
  rw [Complex.ofReal_one,mul_one]
  exact (phase_quad t).trans_eq (by ring)

end Patterns.Weighted.AxisFlow
