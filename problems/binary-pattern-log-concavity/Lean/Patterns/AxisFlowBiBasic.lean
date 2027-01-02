import Patterns.AxisFlowSepFirst
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# A coefficient calculus in two length variables

Use nested formal power series so every identity is coefficientwise.
The first exponent is the outer index and the second is the inner index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

abbrev Series := PowerSeries (PowerSeries ℝ)

variable {F G : Series}

def xx : Series := PowerSeries.X

def yy : Series := PowerSeries.C PowerSeries.X

def scalar : ℝ →+* Series := PowerSeries.C.comp PowerSeries.C

def entry (F : Series) (i j : ℕ) : ℝ := PowerSeries.coeff j (PowerSeries.coeff i F)

theorem entry_ext (h : ∀ i j, entry F i j = entry G i j) : F=G :=
  PowerSeries.ext fun i => PowerSeries.ext fun j => h i j

@[simp]
theorem entry_zero (i j : ℕ) : entry 0 i j = 0 := by simp [entry]

@[simp]
theorem entry_add (F G : Series) (i j : ℕ) : entry (F+G) i j = entry F i j+entry G i j := by
  simp only [entry,map_add]

@[simp]
theorem entry_sub (F G : Series) (i j : ℕ) : entry (F-G) i j = entry F i j-entry G i j := by
  simp only [entry,map_sub]

@[simp]
theorem entry_neg (F : Series) (i j : ℕ) : entry (-F) i j = -entry F i j := by
  simp only [entry,map_neg]

@[simp]
theorem entry_scale (x : ℝ) (F : Series) (i j : ℕ) :
    entry (scalar x*F) i j = x*entry F i j := by
  simp only [entry,scalar,RingHom.comp_apply,PowerSeries.coeff_C_mul]

theorem entry_sum {ι : Type*} (f : ι → Series) (s : Finset ι) (i j : ℕ) :
    entry (∑ a ∈ s, f a) i j = ∑ a ∈ s, entry (f a) i j := by
  simp only [entry,map_sum]

end Bi

end Patterns.Weighted.AxisFlow
