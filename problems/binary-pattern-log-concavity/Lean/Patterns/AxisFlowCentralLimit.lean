import Patterns.AxisFlowCentralBelow

/-!
# The maximum cost of increasing the order

Use the smaller of the conditional time and 23/50
of the width. Either of the two variance bounds can
be active. The same threshold will set the single-step
distance in the two-slot comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

def timeCap (p s : ℕ) (H : ℝ) :=
  min ((H+((s:ℝ)+1))/((s:ℝ)+1)) (23/50*p)

theorem MomentBounds.time (h : MomentBounds p s H V x y) :
    205/1000*p ≤ timeCap p s H ∧ timeCap p s H ≤ 23/50*p ∧
    timeCap p s H*((s:ℝ)+1) ≤ H+((s:ℝ)+1) := by
  have hp : 0 < (s:ℝ)+1 := by positivity
  refine ⟨le_min ?_ ?_,min_le_right _ _,(le_div_iff₀ hp).mp (min_le_left _ _)⟩
  · rw [le_div_iff₀ hp]
    linarith only [h.floor,hp]
  linarith only [Nat.cast_nonneg (α:=ℝ) p]

theorem MomentBounds.charge (h : MomentBounds p s H V (57/100) (114/1000))
    (hp : 55 ≤ p) :
    V ≤ 57/100*timeCap p s H*H := by
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < (s:ℝ)+1 := by positivity
  rw [timeCap]
  rcases le_total ((H+((s:ℝ)+1))/((s:ℝ)+1)) (23/50*p) with ht|ht
  · rw [min_eq_left ht]
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc,div_mul_eq_mul_div,mul_div_cancel₀ _ hs.ne']
    linarith only [h.scale]
  rw [min_eq_right ht]
  rw [le_div_iff₀ hs] at ht
  have he : 44/100*((s:ℝ)+1)*p ≤ H := by
    linarith only [ht,mul_le_mul_of_nonneg_left hp' hs.le,hs]
  linarith only [h.width,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) p),
    mul_nonneg hs.le (sq_nonneg (p:ℝ))]

theorem cap_charge (h : FullBounds p s f) (hp : 55 ≤ p) :
    freeMean f (s+1)+1-freeMean f s ≤ 57/100*timeCap p s (freeMean f s) := by
  have hp' : 0 < p := by omega
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) h.floor)
  rw [mul_comm _ (57/100*_)]
  exact h.charge hp

end Patterns.Weighted.AxisFlow
