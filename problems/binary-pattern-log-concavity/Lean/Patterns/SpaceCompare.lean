import Patterns.SpaceValue

/-!
# An integer comparison of slopes

The side with factor 4 comes from the reference line. The other
side uses three binomial coefficients with their boundary terms.
An exact tie in this integer test is kept separate.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Filter Topology

variable {c : Center} {P K m v : ℕ}

def threshold (c : Center) (m v : ℕ) := 4*(center c m v)^2

def pressure (P K : ℕ) (c : Center) (m v : ℕ) :=
  (c.k+1)*left c m v*right c m v*((firstOddAtLeast K+2)*P^2)

theorem Strip.limit (h : Strip c m v) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 (speed c (m+1) m m)) := by
  have he := scaled (e:=0) h.left.1 h.center.1 h.right.1 (by omega)
  rwa [if_pos rfl] at he

theorem Strip.le (h : Strip c m v) (hp : 1 ≤ P) (K : ℕ) :
    Ray.rate P (firstOddAtLeast K) ≤ speed c (m+1) m m ↔
      threshold c m v ≤ pressure P K c m v := by
  have he : 0 < (Space.center c m v : ℝ) := h.center.2 ▸ h.center.1.pos
  have hf : 0 < (P:ℝ) := by exact_mod_cast hp
  rw [Ray.rate,speed,h.left.2,h.center.2,h.right.2,
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold threshold pressure
  norm_cast

theorem Strip.lt (h : Strip c m v) (hp : 1 ≤ P) (K : ℕ) :
    Ray.rate P (firstOddAtLeast K) < speed c (m+1) m m ↔
      threshold c m v < pressure P K c m v := by
  have he : 0 < (Space.center c m v : ℝ) := h.center.2 ▸ h.center.1.pos
  have hf : 0 < (P:ℝ) := by exact_mod_cast hp
  rw [Ray.rate,speed,h.left.2,h.center.2,h.right.2,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold threshold pressure
  norm_cast

theorem Strip.needed (h : Strip c m v) (hp : 1 ≤ P)
    (hf : ∃ᶠ z : ℝ in atTop, fails P K c z) : threshold c m v ≤ pressure P K c m v :=
  (h.le hp K).mp (necessary hp hf h.limit)

theorem Strip.wins (h : Strip c m v) (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (he : threshold c m v < pressure P K c m v) : ∀ᶠ z : ℝ in atTop, fails P K c z := by
  have hl := h.limit.eventually_const_lt ((h.lt hp K).mpr he)
  have hs := (row_limit c _ h.center.1.bound).eventually_const_lt h.center.1.pos
  filter_upwards [hl,hs,eventually_gt_atTop (0:ℝ)] with z hz hi hz'
  refine ⟨hc,?_,?_⟩
  · exact (div_pos_iff_of_pos_right (pow_pos hz' m)).mp hi
  have hd := Slope.lower hp hk hz'.le
  have ht : 0 < scale 1 K := by unfold scale; positivity
  linarith only [(lt_div_iff₀ hz').mp hz,hd,ht]

end Patterns.Weighted.Space
