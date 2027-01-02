import Patterns.ThreeBitWords

/-!
# The larger length wins every positive weight comparison in a tie

The top coefficients cancel. The two lists start with a positive
constant and with a positive linear term, respectively. Their
remaining coefficients are nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis FiniteAxis.IntPoly

variable {j d : ℕ} {c e : Center} {z : ℝ}

theorem third : difference 3 2 = [32725,429450,2465925,6546400,5488000,0] := by
  decide +kernel

theorem fifth : difference 5 1 =
    [0,280,14084,289156,2928660,15995616,48324192,71265600,33784128,0] := by
  decide +kernel

theorem tie_positive (h : tied j d) (hz : 0 < z) :
    0 < value z (difference j d) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [third]
    norm_num [value]
    positivity
  rw [fifth]
  norm_num [value]
  positivity

theorem resolve (ht : tied j d) (hc : Chosen j c) (he : Position j d e) (hz : 0 < z) :
    c.gap z < e.gap z := by
  have hb : best j = d+1 := by rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rw [Chosen,hb] at hc
  exact improves hc he hz (tie_positive ht hz)

end Patterns.Weighted.ThreeBit
