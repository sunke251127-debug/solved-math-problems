import Patterns.AxisFlowHighChange

/-!
# An error recurrence for consecutive rows

The previous error enters with the opposite sign.
The single-step probability multiplies the local
error from the walk. A separate term accounts for
the translated double step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_error_step (hp : 18 ≤ W) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hu : q ≤ 1) (ha : |q-A| ≤ 6*t*q)
    (hb : (W-1)/2 ≤ B ∧ B ≤ (W+1)/2)
    (hw : (W+1)/2-2*W*t ≤ U ∧ U ≤ (W+1)/2)
    (hv : (1-t/10000000)*W ≤ V ∧ V ≤ W) :
    |q*U+(1-q)*(V-x)-(A*((W+1)/2)+(1-A)*(W-B))+(1-q)*(x-B)| ≤
      (3*q+1/10000000)*W*t := by
  have h := fraction_times (d:=B-(W-1)/2) ha (by linarith only [hb.1])
    (by linarith only [hb.2])
  have hh := mul_le_mul_of_nonneg_right hp (mul_nonneg ht hq)
  have hh' := mul_nonneg ht hq
  apply abs_le.mpr
  constructor
  · linarith only [h.1,hh,hh',mul_le_mul_of_nonneg_left hw.1 hq,
      mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr hu)]
  linarith only [h.2,hh,hh',mul_le_mul_of_nonneg_left hw.2 hq,
    mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hu),
    mul_nonneg (by linarith only [hp] : 0 ≤ W) ht]

theorem HighRow.error_start (H : HighRow m p n r s) :
    |meanError m p n 0 s| ≤ 6*(p:ℝ)*loadFactor p n s := by
  have hi := Nat.zero_le r
  obtain ⟨hq,hu⟩ := H.cond_bounds m hi
  rw [meanError,H.decline_start,lead_initial,H.width_eq]
  exact high_initial H.width_real H.load.1.le hq.le hu (H.fraction hi) (H.walk_band hi)

theorem HighRow.error_step (H : HighRow m p n r s) (hi : i+1 ≤ r) :
    |meanError m p n (i+1) s+(1-conditional m p n (i+1) s)*meanError m p n i s| ≤
      (3*conditional m p n (i+1) s+1/10000000)*p*loadFactor p n s := by
  obtain ⟨hl,hu⟩ := H.cond_bounds m hi
  have hh := baseline_band m H.edge i
  rw [H.width_eq] at hh
  have hv := H.shift (by omega : i ≤ r) le_rfl
  unfold meanError
  rw [H.decline_step m hi,baseline_step,H.width_eq]
  exact high_error_step H.width_real H.load.1.le hl.le hu
    (H.fraction hi) hh (H.walk_band hi) hv

end Patterns.Weighted.AxisFlow
