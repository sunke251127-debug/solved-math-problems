import Patterns.AxisFlowHighDistance

/-!
# Bounds for the mean delay

Average the translated Pascal estimate over
the actual distribution of the first step. The
result retains the load factor for very long words.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.walk_sum (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) :
    walkDrop m p n i s * walk m p n i 0 s =
      ∑ t ∈ range p, (freeMean (tier m p n i 0) s-freeMean (tier m p n i (t+1)) s)*
        tier m p n i (t+1) s := by
  rw [walkDrop,sub_mul,mean_mul (H.walk_pos m hi),firstMoment]
  simp only [walk,zero_add,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have hf := H.pos m hi (mem_range.mp ht : t+1 ≤ p)
  rw [sub_mul,mean_mul hf,firstMoment]

theorem HighRow.walk_distance (H : HighRow m p n r s) (hi : i ≤ r) :
    (1-loadFactor p n s/10000000)*Patterns.Weighted.AxisFlow.distance m p n i s ≤ walkDrop m p n i s*walk m p n i 0 s ∧
    walkDrop m p n i s*walk m p n i 0 s ≤ Patterns.Weighted.AxisFlow.distance m p n i s := by
  rw [H.walk_sum m hi,Patterns.Weighted.AxisFlow.distance,mul_sum]
  constructor
  · apply sum_le_sum
    intro t ht
    rw [← mul_assoc,← Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (H.shift hi (mem_range.mp ht : t+1 ≤ p)).1
      (H.pos m hi (mem_range.mp ht)).le
  apply sum_le_sum
  intro t ht
  rw [← Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (H.shift hi (mem_range.mp ht : t+1 ≤ p)).2
    (H.pos m hi (mem_range.mp ht)).le

theorem HighRow.walk_band (H : HighRow m p n r s) (hi : i ≤ r) :
    ((p:ℝ)+1)/2-2*p*loadFactor p n s ≤ walkDrop m p n i s ∧
    walkDrop m p n i s ≤ ((p:ℝ)+1)/2 := by
  have hw := H.walk_pos m hi
  obtain ⟨hl,hu⟩ := H.walk_distance hi
  have ht : 0 ≤ 1-loadFactor p n s/10000000 := by linarith only [H.load.2]
  refine ⟨?_,le_of_mul_le_mul_right (hu.trans (H.distance_upper m hi)) hw⟩
  apply le_of_mul_le_mul_right _ hw
  have hh := (mul_le_mul_of_nonneg_left (H.distance_lower m hi) ht).trans hl
  have he := mul_nonneg H.load.1.le hw.le
  linarith only [hh,mul_le_mul_of_nonneg_right H.width_real he,he,
    mul_nonneg (sq_nonneg (loadFactor p n s)) (show 0 ≤ ((p:ℝ)+1)*walk m p n i 0 s by positivity)]

end Patterns.Weighted.AxisFlow
