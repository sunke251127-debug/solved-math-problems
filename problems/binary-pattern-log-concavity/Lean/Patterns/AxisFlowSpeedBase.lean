import Patterns.AxisFlowSpeedPrefix
import Patterns.AxisFlowDilation

/-!
# The length estimate for the free row

The backward difference of a free row is known
exactly. A tangent at half a width per free degree
is obtained by completing one square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def budgetAt (p n s r a : ℕ) (u v : ℝ) :=
  ((n:ℝ)-a-((s:ℝ)+(r:ℝ)/2)*p)*u + ((s:ℝ)/4+(r:ℝ)/10)*(p:ℝ)^2*(u-v)

theorem budget_base (p n a : ℕ) (hs : 1 ≤ s) :
    0 ≤ budgetAt p n s 0 a (shifted n s a) (shifted n s (a+1)) := by
  rcases lt_or_ge a n with ha|ha
  · have hh := dilate_base n s a
    unfold dilation at hh
    rw [Nat.cast_zero,sub_zero] at hh
    have he : (a:ℝ) < n := by exact_mod_cast ha
    have ht := congrArg (fun x : ℝ => (s:ℝ)*(p:ℝ)^2*x) hh
    unfold budgetAt
    rw [Nat.cast_zero]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    have hf : 0 ≤ shifted n s a := main_nn p n s 0 a (z:=0) le_rfl
    linarith only [ht,mul_nonneg (sq_nonneg ((n:ℝ)-a-(s:ℝ)*p/2)) hf]
  have h₀ : shifted n s a = 0 := no_space p n s 0 a 0 hs ha
  have h₁ : shifted n s (a+1) = 0 := no_space p n s 0 (a+1) 0 hs (by omega)
  simp [budgetAt,h₀,h₁]

theorem main_decreases (p n r a : ℕ) (hs : 1 ≤ s) (hz : 0 ≤ z) :
    main p n s r (a+1) z ≤ main p n s r a z := by
  obtain _|s := s
  · omega
  rw [slot p n s r a]
  exact le_add_of_nonneg_right (main_nn _ _ _ _ _ hz)

theorem main_convex (p n r a : ℕ) (hs : 2 ≤ s) (hz : 0 ≤ z) :
    main p n s r (a+1) z - main p n s r (a+1+1) z ≤
      main p n s r a z - main p n s r (a+1) z := by
  obtain _|s := s
  · omega
  linarith only [slot p n s r a z,slot p n s r (a+1) z,
    main_decreases p n r (a+1) (by omega : 1 ≤ s) hz]

end Patterns.Weighted.AxisFlow
