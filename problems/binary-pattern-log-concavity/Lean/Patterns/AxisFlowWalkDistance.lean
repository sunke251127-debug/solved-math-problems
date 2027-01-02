import Patterns.AxisFlowWalkMass

/-!
# An upper bound on the ordinary displacement

Pair each offset with its reflection. The smaller
offset has at least as much mass. The weighted mean
therefore cannot exceed the unweighted midpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem reflected_upper (p : ℕ) (f : ℕ → ℝ)
    (h : ∀ t ∈ range p, ∀ u ∈ range p, t ≤ u → f u ≤ f t) :
    (∑ t ∈ range p, ((t:ℝ)+1)*f t) ≤ ((p:ℝ)+1)/2*(∑ t ∈ range p, f t) := by
  rw [mul_sum]
  apply reflection_le
  intro t ht
  let u := p-1-t
  have hu : u ∈ range p := by
    have := mem_range.mp ht
    exact mem_range.mpr (by unfold u; omega)
  have he : (p:ℝ) = t+u+1 := by
    have := mem_range.mp ht
    exact_mod_cast (show p=t+u+1 by unfold u; omega)
  change ((t:ℝ)+1)*f t + ((u:ℝ)+1)*f u ≤ ((p:ℝ)+1)/2*f t+((p:ℝ)+1)/2*f u
  rw [he]
  rcases le_total t u with hl|hl
  · linarith only [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hl : (t:ℝ) ≤ u))
      (sub_nonneg.mpr (h t ht u hu hl))]
  linarith only [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hl : (u:ℝ) ≤ t))
    (sub_nonneg.mpr (h u hu t ht hl))]

theorem LongRange.distance_upper (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    distance m p n i s ≤ ((p:ℝ)+1)/2*walk m p n i 0 s := by
  simp only [distance,walk,zero_add]
  apply reflected_upper
  intro t _ u hu ht
  exact tier_decreasing m (le_trans (by decide) h.hp)
    (h.room (by omega : i ≤ r+1) (mem_range.mp hu : u+1 ≤ p)) h.order_le (by omega)

end Patterns.Weighted.AxisFlow
