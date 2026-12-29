import Patterns.AxisFlowBiMinor

/-!
# Signs on the two sides of the diagonal

A good series is antisymmetric and nonnegative above the diagonal.
The weaker test reserves a possible exception at length difference one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

structure Good (F : Series) : Prop where
  skew : ∀ i j : ℕ, entry F j i = -entry F i j
  pos : ∀ i j : ℕ, i < j → 0 ≤ entry F i j

def Stable (S : Series) : Prop := ∀ F : Series, Good F → Good (F*S)

def Weak (F : Series) : Prop :=
  ∀ S : Series, Stable S → ∀ i j : ℕ, i+2 ≤ j → 0 ≤ entry (F*S) i j

theorem Good.zero : Good 0 := by
  constructor <;> intros <;> simp

theorem Good.add (hf : Good F) (hg : Good G) : Good (F+G) := by
  constructor
  · intro i j
    rw [entry_add,entry_add,hf.skew i j,hg.skew i j]
    ring
  intro i j hij
  rw [entry_add]
  exact add_nonneg (hf.pos i j hij) (hg.pos i j hij)

theorem Good.scale (hf : Good F) (hx : 0 ≤ x) : Good (scalar x*F) := by
  constructor
  · intro i j
    rw [entry_scale,entry_scale,hf.skew i j,mul_neg]
  intro i j hij
  rw [entry_scale]
  exact mul_nonneg hx (hf.pos i j hij)

theorem Good.mul (hf : Good F) (hs : Stable S) : Good (F*S) := hs F hf

theorem Good.weak (hf : Good F) : Weak F :=
  fun _ hs i j hij => (hf.mul hs).pos i j (by omega)

theorem Good.diag (hf : Good F) (i : ℕ) : entry F i i=0 := by
  linarith only [hf.skew i i]

theorem good_minor (h : Precedes f g) : Good (minor f g) := by
  constructor
  · intro i j
    rw [entry_minor,entry_minor]
    ring
  intro i j hij
  rw [entry_minor]
  exact sub_nonneg.mpr (h i j hij.le)

end Bi

end Patterns.Weighted.AxisFlow
