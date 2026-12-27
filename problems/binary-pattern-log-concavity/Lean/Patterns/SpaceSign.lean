import Patterns.FiniteAxisOdd

/-!
# A definite sign beyond an integer height

Integer coefficients are listed in ascending order. Reading down
from the end skips all cancelled terms. Beyond 1 + the largest
absolute coefficient a nonzero tail has magnitude at least 1
and determines the sign at the next Horner step.
-/

noncomputable section
namespace Patterns.Weighted.Space
open FiniteAxis.IntPoly Filter

def lead : Coeff → ℤ
  | [] => 0
  | a :: f => let b := lead f; if b = 0 then a else b

def height : Coeff → ℕ
  | [] => 0
  | a :: f => max (a.natAbs+1) (height f)

theorem sign (f : Coeff) {z : ℝ} (hz : (height f : ℝ) ≤ z) :
    (lead f = 0 → value z f = 0) ∧
    (0 < lead f → 1 ≤ value z f) ∧ (lead f < 0 → value z f ≤ -1) := by
  induction f with
  | nil => simp [lead,value]
  | cons a f ih =>
    have hb : ((a.natAbs:ℝ)+1) ≤ z := le_trans (by
      exact_mod_cast (show a.natAbs+1 ≤ height (a::f) from le_max_left _ _)) hz
    have hh := ih (le_trans (by
      exact_mod_cast (show height f ≤ height (a::f) from le_max_right _ _)) hz)
    have hz' : 0 ≤ z := le_trans (by positivity) hz
    simp only [lead,value]
    by_cases h : lead f = 0
    · simp only [if_pos h,hh.1 h,mul_zero,add_zero]
      refine ⟨fun ha => by rw [ha,Int.cast_zero],fun ha => ?_,fun ha => ?_⟩
      · exact_mod_cast (show (1:ℤ) ≤ a by omega)
      · exact_mod_cast (show a ≤ (-1:ℤ) by omega)
    simp only [if_neg h]
    refine ⟨fun he => (h he).elim,fun hp => ?_,fun hn => ?_⟩
    · have ha : -(a:ℝ) ≤ (a.natAbs:ℝ) := by
        have h' := (Int.cast_le (R:=ℝ)).mpr (show -a ≤ (a.natAbs:ℤ) by omega)
        rwa [Int.cast_neg,Int.cast_natCast] at h'
      linarith only [ha,hb,mul_le_mul_of_nonneg_left (hh.2.1 hp) hz']
    · have ha : (a:ℝ) ≤ (a.natAbs:ℝ) := by
        have h' := (Int.cast_le (R:=ℝ)).mpr (show a ≤ (a.natAbs:ℤ) by omega)
        rwa [Int.cast_natCast] at h'
      linarith only [ha,hb,mul_le_mul_of_nonneg_left (hh.2.2 hn) hz']

theorem sign_iff (f : Coeff) {z : ℝ} (hz : (height f : ℝ) ≤ z) :
    0 < lead f ↔ 0 < value z f := by
  obtain ⟨h₁,h₂,h₃⟩ := sign f hz
  refine ⟨fun ha => zero_lt_one.trans_le (h₂ ha),fun ha => ?_⟩
  rcases lt_trichotomy (lead f) 0 with h|h|h
  · linarith only [h₃ h,ha]
  · exact (ha.ne' (h₁ h)).elim
  · exact h

end Patterns.Weighted.Space
