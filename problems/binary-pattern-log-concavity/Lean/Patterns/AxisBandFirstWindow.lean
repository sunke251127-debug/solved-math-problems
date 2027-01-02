import Patterns.AxisBandSix
import Patterns.AxisFlowRegularFloor

/-!
# A longer initial interval at the first cutoff

At weights through 5/4 all finite supported centers are
strict. Above this endpoint a violating pattern has fewer
than eight times the weight in bits. The score and the
length of the word are still unbounded.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis

variable {p : ℕ} {c : Center} {z : ℝ}

def past (p : ℕ) (z : ℝ) : Prop :=
  (p:ℝ)*(p-1) < 8*((p:ℝ)-3)*z

theorem past_bounds (hp : 4 ≤ p) (he : past p z) :
    5/4 < z ∧ (p:ℝ)+2 < 8*z := by
  have hr : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ ((p:ℝ)-5)*(p-6) := by
    rcases le_or_gt p 5 with hl|hl
    · have h : (p:ℝ) ≤ 5 := by exact_mod_cast hl
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p from hl)
    exact mul_nonneg (by linarith) (by linarith)
  have hh : 0 < (p:ℝ)-3 := by linarith
  unfold past at he
  constructor <;> apply lt_of_mul_lt_mul_left _ hh.le <;> linarith only [he,hq]

theorem first_past (hz : 0 ≤ z) (hi : 0 < c.row z c.k)
    (he : c.gap z ≤ reference 1 1 z) : 4 ≤ c.p ∧ past c.p z := by
  have hc : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hp : 4 ≤ c.p := by
    by_contra! hp
    exact (first_short (by omega) hz hi).not_ge he
  have hk := ScoreThree.four_le le_rfl le_rfl (first_cap hz) hc hi he
  have hl : 1 < z := lt_of_not_ge fun h =>
    (unit_strict le_rfl le_rfl ⟨hz,h⟩ c hc hi).not_ge he
  refine ⟨hp,?_⟩
  exact lt_of_not_ge fun ht => (AxisFlow.long_first hp hk hl ht hi).not_ge he

theorem first_window_strict (hz : z ∈ Set.Icc (0:ℝ) (5/4)) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  apply lt_of_not_ge
  intro he
  obtain ⟨hp,ht⟩ := first_past hz.1 hi he
  exact (past_bounds hp ht).1.not_ge hz.2

theorem first_window : Set.Icc (0:ℝ) (5/4) ⊆ valid 1 1 := by
  intro z hz
  rw [valid_iff le_rfl le_rfl hz.1]
  exact fun _ _ hi => (first_window_strict hz hi).le

theorem first_window_iff (hz : 0 ≤ z) :
    z ∈ valid 1 1 ↔ ∀ c : Center, 4 ≤ c.p → past c.p z → 4 ≤ c.k → c.three →
      2*c.k+c.p ≤ c.n+4 → reference 1 1 z ≤ c.gap z := by
  rw [six_iff hz]
  constructor
  · exact fun h c hp _ => h c hp
  intro h c hp hk ht hn
  by_contra! he
  have hi := ((c.three_iff hz (by omega)).mp ht).2.1
  exact he.not_ge (h c hp (first_past hz hi he.le).2 hk ht hn)

end Patterns.Weighted.AxisBand
