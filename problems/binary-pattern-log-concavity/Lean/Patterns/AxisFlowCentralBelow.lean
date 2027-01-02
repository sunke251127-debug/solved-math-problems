import Patterns.AxisFlowCentralRise

/-!
# Interlacing in the other direction with a marked edge

The double step uses the upper comparison at a
translated offset. The single steps and the possible
initial mark all lie on the same side of the target.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.walk_bottom (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    atOrder m p n s i (a+p)*walk m p n i a (s+1) ≤ firstMoment (walk m p n i a) (s+1) := by
  have hh (j : ℕ) (hj : j ∈ range p) :
      atOrder m p n s i (a+p)*tier m p n i (a+j+1) (s+1) ≤
        firstMoment (tier m p n i (a+j+1)) (s+1) := by
    have := mem_range.mp hj
    have ht : a+j+1 ≤ a+p := by omega
    have hf := (h.shift ht).fewer (by omega : i ≤ i+2)
    have hv := (hf.mass_pos m hp (by omega) (by omega)).2
    rw [← mean_mul hv]
    exact mul_le_mul_of_nonneg_right (h.pair.before ht m hp hs hi) hv.le
  simpa only [firstMoment,walk,← mul_sum] using sum_le_sum hh

theorem Inside.below (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    atOrder m p n s i (a+p) ≤ atOrder m p n s (i+1) a := by
  have hh := h.walk_bottom m hp hs hi
  have ht := ((h.fewer (by omega : i+1 ≤ i+4)).mass_pos m hp (by omega) (by omega)).2
  unfold atOrder at hh ⊢
  apply le_of_mul_le_mul_right _ ht
  rw [mean_mul ht]
  cases i with
  | zero =>
    have hf := ((h.fewer (by omega : 0 ≤ 0+4)).mass_pos m hp (by omega) (by omega)).2
    have hw := mul_le_mul_of_nonneg_right
      (h.pair.before (Nat.le_add_right a p) m hp hs hi) hf.le
    unfold atOrder at hw
    rw [mean_mul hf] at hw
    rw [firstMoment,expand_one,expand_one]
    unfold firstMoment at hw hh
    linarith only [hh,mul_le_mul_of_nonneg_left hw m.hb]
  | succ i =>
    have hf := ((h.pair.fewer (by omega : i ≤ i+1+2)).mass_pos m hp (by omega) (by omega)).2
    have hw := mul_le_mul_of_nonneg_right
      ((h.pair.fewer (by omega : i+2 ≤ i+1+2)).order m hp (by omega) (by omega)) hf.le
    unfold atOrder at hw
    rw [mean_mul hf] at hw
    rw [ordinary_mix,expand_two m p n i a (s+1)]
    linarith only [hh,mul_le_mul_of_nonneg_left hw m.hz]

end Patterns.Weighted.AxisFlow
