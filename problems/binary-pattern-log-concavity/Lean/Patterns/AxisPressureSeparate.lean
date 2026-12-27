import Patterns.AxisPressureStrip
import Patterns.AxisPressureLarge

/-!
# Two explicit ranges containing all valid weights

The separating interval is closed at both ends.
All the failures here admit finite witnesses above every
fixed score threshold, with actual parameter exactly P.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand

variable {P K : ℕ} {z : ℝ}

theorem Dip.finite (h : Dip P K z) (hp : 55 ≤ P) (hz : 0 < z) (N : ℕ) :
    ∃ c : Center, c.base = false ∧ c.start = false ∧ c.a = P ∧ c.b = 0 ∧
      N < c.k ∧ 2*c.k ≤ c.n ∧ 0 < c.row z c.k ∧ c.gap z < reference P K z := by
  obtain ⟨_,hx,he⟩ := h
  exact witness (by omega) hx hz he N

theorem Dip.excludes (h : Dip P K z) (hp : 55 ≤ P) (hz : 0 < z) :
    z ∉ valid P K := by
  obtain ⟨_,hx,he⟩ := h
  exact fun hv => he.not_ge (valid_profile (by omega) hz hv le_rfl hx)

theorem separate (hp : 55 ≤ P) (hk : 278 ≤ K) (hz : 0 < z) (hv : z ∈ valid P K) :
    (z/(P:ℝ)^2 < 506 ∧ drop P (firstOddAtLeast K) z < 3/100) ∨
    (756 < z/(P:ℝ)^2 ∧ 1/4 < drop P (firstOddAtLeast K) z) := by
  rcases lt_or_ge (z/(P:ℝ)^2) 506 with h|h
  · exact .inl ⟨h,early_drop (by omega) hk hz h.le⟩
  have hu : 756 < z/(P:ℝ)^2 :=
    lt_of_not_ge fun he => (strip hp hk h he).excludes hp hz hv
  exact .inr ⟨hu,lt_of_not_ge fun hd => (after_strip hp hk hu.le hd).excludes hp hz hv⟩

theorem excluded_strip (hp : 55 ≤ P) (hk : 278 ≤ K)
    (hl : 506*(P:ℝ)^2 ≤ z) (hu : z ≤ 756*(P:ℝ)^2) (N : ℕ) :
    ∃ c : Center, c.fits P K ∧ c.p = P ∧ N < c.k ∧
      0 < c.row z c.k ∧ c.gap z < reference P K z := by
  have hp' : 0 < P := by omega
  have hd := strip hp hk ((le_div_iff₀ (by positivity)).mpr hl)
    ((div_le_iff₀ (by positivity)).mpr hu)
  obtain ⟨c,_,_,ha,hb,hk',_,hi,hg⟩ := hd.finite hp (lt_of_lt_of_le (by positivity) hl) (max N K)
  have he : c.p = P := by simp [Center.p,ha,hb]
  exact ⟨c,⟨he.ge,by omega⟩,he,by omega,hi,hg⟩

end Patterns.Weighted.AxisPressure
