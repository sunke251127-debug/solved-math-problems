import Patterns.AxisFlowPremium

/-!
# Exact first correction in terms of the odd premium

The first correction in direction IV equals the
two-slot mean consumption plus one, less the
premium times the full order. All terms here are
at the original activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem correction_identity (m : Model Z) (hp : m.p = (p:ℝ))
    (hb : m.boundary = 0) (hi : (i+1)%2=1) :
    firstCoeff p (i+1) m.z =
      baseline m i + baseline m (i+1) + 1 - ((i:ℝ)+2)*premium m (i+1) := by
  have hy : Eventual.y m = coord p m.z := by rw [Eventual.y,disc,hp,coord]
  rw [← baseline_drop m hb hi]
  have h₀ := baseline_diff m i
  have h₁ := baseline_diff m (i+1)
  rw [monomers_ratio m hb,monomers_ratio m hb,ratio_parity m hb,ratio_parity m hb,
    if_pos (by omega : i%2=0),if_neg (by omega : (i+1)%2 ≠ 0),hy,hp] at h₀
  rw [monomers_ratio m hb,monomers_ratio m hb,ratio_parity m hb,ratio_parity m hb,
    if_pos (by omega : (i+2)%2=0),if_neg (by omega : (i+1)%2 ≠ 0),hy,hp] at h₁
  rw [firstCoeff,profile,Nat.add_sub_cancel]
  push_cast at h₀ h₁ ⊢
  linear_combination ((i:ℝ)+1)/2*h₀ - ((i:ℝ)+3)/2*h₁

theorem correction_budget (m : Model Z) (hp : m.p = (p:ℝ))
    (hb : m.boundary = 0) (hi : (i+1)%2=1) (hc : 0 ≤ firstCoeff p (i+1) m.z) :
    ((i:ℝ)+2)*premium m (i+1) ≤ baseline m i + baseline m (i+1)+1 := by
  rw [correction_identity m hp hb hi] at hc
  exact sub_nonneg.mp hc

end Patterns.Weighted.AxisFlow
