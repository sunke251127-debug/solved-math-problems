import Patterns.AxisFlowHighFraction

/-!
# The distribution of offsets on a single step

The difference between the two probabilities
is measured relative to the conditional one.
The average delay uses the same retained fraction
and a reflection of the offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.fraction (H : HighRow m p n r s) (hi : i ≤ r) :
    |conditional m p n i s-lead m i| ≤ 6*loadFactor p n s*conditional m p n i s := by
  obtain ⟨hl,hu⟩ := H.ratio hi
  have ht := H.load.1.le
  have hh : lead m i ≤ 3*conditional m p n i s := by
    linarith only [hl,mul_le_mul_of_nonneg_right H.load.2 (lead_pos m i).le]
  apply abs_le.mpr
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hh ht]
  linarith only [hu,mul_nonneg ht (H.cond_bounds m hi).1.le]

theorem HighRange.distance_lower (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) :
    (1-2*loadFactor p n s)*(((p:ℝ)+1)/2)*walk m p n i 0 s ≤ distance m p n i s := by
  have hh := (walk_limits m H.p_pos (H.room (by omega : i+1 ≤ r+2)) H.upper).2
  have hw : 0 ≤ 1-2*loadFactor p n s := by linarith only [H.load.2]
  have ht (t : ℕ) (ht : t ∈ range p) :=
    mul_le_mul_of_nonneg_left (H.keeps m hi (mem_range.mp ht : t+1 ≤ p))
      (show 0 ≤ (t:ℝ)+1 by positivity)
  have hu := sum_le_sum ht
  rw [← sum_mul,sum_distance] at hu
  unfold distance
  linarith only [hu,mul_le_mul_of_nonneg_left hh
    (mul_nonneg hw (show 0 ≤ (p:ℝ)+1 by positivity))]

theorem HighRange.distance_upper (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) :
    distance m p n i s ≤ ((p:ℝ)+1)/2*walk m p n i 0 s := by
  simp only [distance,walk,zero_add]
  apply reflected_upper
  intro t _ u hu ht
  exact tier_decreasing m H.p_pos
    ((H.place hi (mem_range.mp hu : u+1 ≤ p)).room H) H.upper (by omega)

end Patterns.Weighted.AxisFlow
