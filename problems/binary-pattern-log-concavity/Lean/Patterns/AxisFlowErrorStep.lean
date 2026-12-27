import Patterns.AxisFlowChanges

/-!
# The signed one-step error

Subtract the unconditioned relation from the
conditional one. The previous error enters with a
negative coefficient. The change of mixing weight
multiplies an interval of width at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

def meanError (m : Model Z) (p n i s : ℕ) := decline m p n i s - baseline m i

theorem fraction_times {q a d : ℝ} (hh : |q-a| ≤ x)
    (hl : 0 ≤ d) (hu : d ≤ 1) :
    -x ≤ (q-a)*d ∧ (q-a)*d ≤ x := by
  rw [← abs_le,abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hh

theorem error_bound {P q A U V B : ℝ} (hp : 4 ≤ P) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hu : q ≤ 1) (ha : |q-A| ≤ 2*t*q)
    (hb : (P-1)/2 ≤ B ∧ B ≤ (P+1)/2)
    (hw : (P+1)/2-P*t ≤ U ∧ U ≤ (P+1)/2)
    (hv : (1-t^2/2)*P ≤ V ∧ V ≤ P) :
    -(2*P*t*q+P*t^2/2) ≤
      q*U+(1-q)*(V-x)-(A*((P+1)/2)+(1-A)*(P-B))+(1-q)*(x-B) ∧
    q*U+(1-q)*(V-x)-(A*((P+1)/2)+(1-A)*(P-B))+(1-q)*(x-B) ≤ 2*P*t*q := by
  have h := fraction_times (d:=B-(P-1)/2) ha (by linarith only [hb.1])
    (by linarith only [hb.2])
  have hh := mul_le_mul_of_nonneg_right hp (mul_nonneg ht hq)
  have hh' := mul_nonneg ht hq
  constructor
  · linarith only [h.1,hh,hh',mul_le_mul_of_nonneg_left hw.1 hq,
      mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg (by linarith only [hp] : 0 ≤ P) hq) (sq_nonneg t)]
  linarith only [h.2,hh,hh',mul_le_mul_of_nonneg_left hw.2 hq,
    mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hu)]

theorem LongRange.error_step (h : LongRange p n r s) (m : Model Z) (hw : m.p=(p:ℝ))
    (hb : m.boundary ≤ 1) (hi : i+1 ≤ r) :
    -(2*(p:ℝ)*loadFactor p n s*conditional m p n (i+1) s+p*loadFactor p n s^2/2) ≤
      meanError m p n (i+1) s+(1-conditional m p n (i+1) s)*meanError m p n i s ∧
    meanError m p n (i+1) s+(1-conditional m p n (i+1) s)*meanError m p n i s ≤
      2*(p:ℝ)*loadFactor p n s*conditional m p n (i+1) s := by
  obtain ⟨hl,hu⟩ := h.cond_bounds m hi
  have hh := baseline_band m hb i
  rw [hw] at hh
  have hv := h.shift m (by omega : i ≤ r) le_rfl
  unfold meanError
  rw [h.decline_step m hi,baseline_step,hw]
  exact error_bound (by exact_mod_cast h.hp : (4:ℝ) ≤ p) h.load_pos.le hl.le hu
    (h.distance m hw hi).2.2 hh (h.walk_band m hi) hv

end Patterns.Weighted.AxisFlow
