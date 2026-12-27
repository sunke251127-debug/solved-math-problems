import Patterns.DimerSignOutside

/-!
# Only one change of sign in the paired differences

Work at fixed x+y. If one pair is positive, every pair farther
from equality is nonnegative. This form needs neither a choice
of threshold nor a separate convention for tied zero values.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a h x y u v : ℤ}

theorem interior (hh : h=0 ∨ h=1) (hs : x+y=u+v) (ht : x+y ≤ a)
    (hu : 0 ≤ u) (hx : u ≤ x) (hy : x ≤ y) (hv : y ≤ v) (ha : 2*v ≤ a)
    (hp : 0 < paired a h x y) : 0 ≤ paired a h u v := by
  have h₀ : 0 ≤ h := by omega
  have h₁ : 2*x ≤ a := by omega
  have h₂ : 2*y ≤ a := by omega
  have h₃ : 2*u ≤ a := by omega
  have h₄ : 0 ≤ x := by omega
  have h₅ : 0 ≤ y := by omega
  have h₆ : 0 ≤ v := by omega
  have hb : 0 ≤ (h:ℝ) := by exact_mod_cast h₀
  have hj : 0 ≤ (a:ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have hi : (x:ℝ)+y ≤ a := by exact_mod_cast ht
  have he : (x:ℝ)+y=(u:ℝ)+v := by exact_mod_cast hs
  rw [paired_eq hh h₄ h₅ h₁ h₂] at hp
  rw [paired_eq hh hu h₆ h₃ ha,← he]
  refine outward (by positivity) (mul_pos (by positivity) (by linarith))
    (sub_nonneg.mpr (by exact_mod_cast hy)) ?_
    (g_nonneg h₀ h₄ h₁) (g_nonneg h₀ h₅ h₂)
    (g_mono h₀ hu hx h₁) (g_mono h₀ h₅ hv ha)
    (div_nonneg (mul_nonneg (unit_nonneg h₁) (unit_nonneg h₂)) (by norm_num))
    (div_nonneg (mul_nonneg (unit_nonneg h₃) (unit_nonneg ha)) (by norm_num)) hp
  exact sub_le_sub (by exact_mod_cast hv) (by exact_mod_cast hx)

theorem crossing (hh : h=0 ∨ h=1) (hs : x+y=u+v) (ht : x+y ≤ a)
    (hx : u ≤ x) (hy : x ≤ y)
    (hp : 0 < paired a h x y) : 0 ≤ paired a h u v := by
  have h₀ : 0 ≤ h := by omega
  rcases hx.eq_or_lt with rfl|hx
  · rw [show v=y by omega]
    exact hp.le
  rcases lt_or_ge a (2*v) with ha|ha
  · exact beyond_right h₀ ha
  rcases lt_or_ge u (-h) with hu|hu
  · exact beyond_left h₀ hu
  rcases lt_or_ge u 0 with hn|hn
  · rw [show u = -1 by omega,show h=1 by omega]
    exact boundary_pair (by omega) ha
  exact interior hh hs ht hn hx.le hy (by omega) ha hp

end Patterns.Weighted.DimerSign
