import Patterns.AxisPressureSides

/-!
# Local data for a possible third interval at high cutoffs

Above the pattern threshold, the front test needs a
length minimum from the left and the back test from the
right. Both keep the actual family, the score and all
neighboring word counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis

variable {P K J : ℕ} {b z : ℝ} {c : Center}

def Front (c : Center) (z : ℝ) : Prop :=
  z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < c.gap z ∧
  fall c.gap z < 3/100 ∧ c.gap z ≤ Joint.trial c z (c.n-1)

def Back (c : Center) (z : ℝ) : Prop :=
  c.gap z < 944/1000 ∧ 1/4 < fall c.gap z ∧ c.gap z ≤ Joint.trial c z (c.n+1) ∧
  (c.gap z < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36)

theorem front_test (hp : 1 ≤ P) (hk : 278 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hl : 55 ≤ c.p) (hh : Edge P K J .left z c)
    (hz : z ≤ b) (hu : b < 506*((max P 55:ℕ):ℝ)^2)
    (hs : drop P (firstOddAtLeast K) b < 3/100) : Front c z := by
  have hk' : 1 ≤ K := by omega
  have h := hh.point hp hk' hj
  have hz' := zero_lt_one.trans (hh.arithmetic hp hk').2
  have hs' := (drop_mono hp hz' hz _).trans_lt hs
  have ht : max P 55 ≤ c.p := max_le h.2.2.1.1.1 hl
  have hl' : 0 < c.p := by omega
  refine ⟨?_,?_,(hh.before hp hk' hz).1.trans_lt hs,h.neighbors.1⟩
  · rw [div_lt_iff₀ (by positivity)]
    exact (hz.trans_lt hu).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ht) 2) (by norm_num))
  exact (high_value hp hk hz' hs').trans_le h.2.2.1.2.2.ge

theorem back_test (hp : 1 ≤ P) (hk : 278 ≤ K)
    (h : Point P K .right z c) (hv : b ∈ valid P K) (hb : 0 < b) (hz : b ≤ z)
    (hl : 756*((max P 55:ℕ):ℝ)^2 < b)
    (hs : 1/4 < drop P (firstOddAtLeast K) b) : Back c z := by
  have hk' : 1 ≤ K := by omega
  obtain ⟨hc,_,he⟩ := h.2.2.1
  have ht := (h.after hp hk' hb hz).2 (active hp hb hs.le).le
  refine ⟨he.le.trans_lt (low_value hp hv hl.le hz),hs.trans_le ht,h.neighbors.2,?_⟩
  exact or_iff_not_imp_left.mpr fun hg => positive_limit hp hk' hc h.1.1
    ((show 124 ≤ K by omega).trans hc.2) he.le (le_of_not_gt hg)

end Patterns.Weighted.AxisPressure
