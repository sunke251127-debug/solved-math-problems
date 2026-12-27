import Patterns.AxisFlowWalkDistance

/-!
# Mean displacement on a single ordinary step

Take the weighted average of the displacement
bounds for the translated rows. The two endpoint
choices and every interior displacement are included.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

def walkDrop (m : Model Z) (p n i s : ℕ) :=
  freeMean (tier m p n i 0) s - freeMean (walk m p n i 0) s

theorem LongRange.walk_sum (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    walkDrop m p n i s * walk m p n i 0 s =
      ∑ t ∈ range p, (freeMean (tier m p n i 0) s-freeMean (tier m p n i (t+1)) s)*
        tier m p n i (t+1) s := by
  rw [walkDrop,sub_mul,mean_mul (h.walk_pos m hi),firstMoment]
  simp only [walk,zero_add,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have hf := h.room_pos m (by omega : i ≤ r+1) (mem_range.mp ht : t+1 ≤ p)
    (by omega : s ≤ s+1)
  rw [sub_mul,mean_mul hf,firstMoment]

theorem LongRange.walk_distance (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    (1-loadFactor p n s^2/2)*distance m p n i s ≤ walkDrop m p n i s*walk m p n i 0 s ∧
    walkDrop m p n i s*walk m p n i 0 s ≤ distance m p n i s := by
  rw [h.walk_sum m hi,distance,mul_sum]
  constructor
  · apply sum_le_sum
    intro t ht
    rw [← mul_assoc,← Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (h.shift m hi (mem_range.mp ht : t+1 ≤ p)).1
      (h.room_pos m (by omega) (mem_range.mp ht) (by omega)).le
  apply sum_le_sum
  intro t ht
  rw [← Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (h.shift m hi (mem_range.mp ht : t+1 ≤ p)).2
    (h.room_pos m (by omega) (mem_range.mp ht) (by omega)).le

theorem walk_price (hp : 4 ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    (x+1)/2-x*t ≤ (1-t^2/2)*((1-4/3*t)*((x+1)/2)) := by
  have hh := mul_nonneg ht (sub_nonneg.mpr hu)
  have hv : 1-3/2*t ≤ (1-t^2/2)*(1-4/3*t) := by
    linarith only [hh,ht,mul_nonneg ht (sq_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ x+1 by linarith),
    mul_le_mul_of_nonneg_right hp ht,ht]

theorem LongRange.walk_band (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    ((p:ℝ)+1)/2-p*loadFactor p n s ≤ walkDrop m p n i s ∧
    walkDrop m p n i s ≤ ((p:ℝ)+1)/2 := by
  have hw := h.walk_pos m hi
  obtain ⟨hl,hu⟩ := h.walk_distance m hi
  have ht : 0 ≤ 1-loadFactor p n s^2/2 := by
    linarith only [pow_le_pow_left₀ h.load_pos.le h.small 2]
  have hp : (4:ℝ) ≤ p := by exact_mod_cast h.hp
  refine ⟨?_,le_of_mul_le_mul_right (hu.trans (h.distance_upper m hi)) hw⟩
  apply le_of_mul_le_mul_right _ hw
  have hh := (mul_le_mul_of_nonneg_left (h.distance_lower m hi) ht).trans hl
  apply le_trans (mul_le_mul_of_nonneg_right (walk_price hp h.load_pos.le h.small) hw.le)
  linarith only [hh]

end Patterns.Weighted.AxisFlow
