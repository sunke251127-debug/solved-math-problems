import Patterns.BesselMixed

/-! Translate the two-parameter classification back to independent
Bessel orders and tilts. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {a b s t : ℝ}

private theorem unit {a : ℝ} (ha : 0 < a) : 1/(1+a) < 1 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem bweight_law (ha : 0 < a) (t : ℝ) :
    bweight a t=law (t/a) (1/(1+a)) := by
  rw [law_bessel _ (by positivity) (unit ha),
      show (1-1/(1+a))/(1/(1+a))=a by field_simp; ring,div_mul_cancel₀ _ ha.ne']
  funext i
  simp [tip,bweight,mul_comm]

theorem bessel_pair_iff (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : 0 < s) :
    GlobalClosed (bweight a t) (bweight b s) ↔ a=b ∧ t=s ∧ 3/2 ≤ a := by
  rw [bweight_law ha,bweight_law hb,
    quadratic_iff (div_pos ht ha) (div_pos hs hb) (by positivity) (unit ha)
      (by positivity) (unit hb)]
  have he : 1/(1+a)=1/(1+b) ↔ a=b := by
    field_simp
    constructor <;> intro h <;> linarith
  have hu : 1/(1+a) ≤ 2/5 ↔ 3/2 ≤ a := by
    field_simp
    constructor <;> intro h <;> linarith
  rw [he,hu,or_iff_right (by positivity : 1/(1+a) ≠ 0)]
  constructor
  · rintro ⟨rfl,he,h⟩
    exact ⟨rfl,(div_left_inj' ha.ne').mp he,h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,rfl,h⟩

theorem bessel_sequence_iff (ha : 0 < a) (hb : 0 < b) :
    GlobalClosed (bessel a) (bessel b) ↔ a=b ∧ 3/2 ≤ a := by
  simpa only [bweight_one,eq_self_iff_true,true_and] using
    bessel_pair_iff ha hb (t := 1) (s := 1) zero_lt_one zero_lt_one

end Patterns.Relative
