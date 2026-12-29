import Patterns.AxisFlowStemSigns

/-!
# The signs over the required parameter ranges

The odd case uses the closed weight interval from 1 to 9/2.
The two nonnegative variables parameterizing it sum to 1/2,
so neither endpoint needs a limiting argument.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem even_valid (hi : 1 ≤ i) (hk : k=2*i+1 ∨ k=2*i+2)
    (ht : 1 ≤ t) (hz : 1 ≤ z) : 0 ≤ evenTest (i:ℝ) k t z := by
  have ha : 0 ≤ (i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
  have hb : 0 ≤ (t:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ht)
  rcases hk with rfl|rfl
  · push_cast
    simpa only [sub_add_cancel] using even_first ha hb (sub_nonneg.mpr hz)
  push_cast
  simpa only [sub_add_cancel] using even_second ha hb (sub_nonneg.mpr hz)

theorem odd_valid (hi : 2 ≤ i) (hs : s=2*i+1 ∨ s=2*i+2)
    (ht : 1 ≤ t) (hz : 1 ≤ z) (hw : z ≤ 9/2) :
    0 ≤ oddTest (i:ℝ) s t z 1 := by
  let c := (z-1)/7
  let d := (9/2-z)/7
  have hc : 0 ≤ c := by unfold c; linarith
  have hd : 0 ≤ d := by unfold d; linarith
  have h₁ : 2*d+9*c=z := by unfold c d; ring
  have h₂ : 2*d+2*c=1 := by unfold c d; ring
  have ha : 0 ≤ (i:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hi)
  rcases hs with rfl|rfl
  · have hb : 0 ≤ (t:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ht)
    push_cast
    simpa only [sub_add_cancel,h₁,h₂] using odd_short ha hb hc hd
  rcases eq_or_lt_of_le ht with rfl|hl
  · push_cast
    simpa only [sub_add_cancel,h₁,h₂] using odd_edge ha hc hd
  have hb : 0 ≤ (t:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ t by omega))
  push_cast
  simpa only [sub_add_cancel,h₁,h₂] using odd_long ha hb hc hd

end Stem

end Patterns.Weighted.AxisFlow
