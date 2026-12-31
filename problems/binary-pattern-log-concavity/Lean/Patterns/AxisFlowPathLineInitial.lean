import Patterns.AxisFlowPathLineMedium

/-!
# An interval of the third ray

Every width and score is included. Finite centers stay strictly above the limiting line.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem strict (hz : z ∈ Set.Icc (0:ℝ) 5) (hc : c.fits 3 1)
    (hi : 0 < c.row z c.k) : reference 3 1 z < c.gap z := by
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict (by decide) le_rfl ⟨hz.1,hu⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz.1 hi
  have hp : 3 ≤ c.p := hc.1
  rcases hp.eq_or_lt with he|he
  · exact Trio.strict he.symm hz.1 hi
  rw [Trio.reference_line hz.1]
  rcases (show c.p=4 ∨ c.p=5 ∨ 6 ≤ c.p by omega) with h|h|h
  · exact four h hk hu.le (by linarith only [hz.2]) hi
  · exact five h hk hu.le hz.2 hi
  exact SixSpread.six_strict h hk hz.1 hi

theorem initial : Set.Icc (0:ℝ) 5 ⊆ valid 3 1 := by
  intro z hz
  exact (valid_iff (by decide) le_rfl hz.1).mpr (fun _ hc hi => (strict hz hc hi).le)

theorem formula (hz : z ∈ Set.Icc (0:ℝ) 5) :
    IsGLB (values 3 1 z) (2/3-4*z/27) ∧ 2/3-4*z/27 ∉ values 3 1 z := by
  rw [← Trio.reference_line hz.1]
  refine ⟨(initial hz).2,?_⟩
  rintro ⟨c,hc,hi,he⟩
  exact (strict hz hc hi).ne he

end PathLine

end Patterns.Weighted.AxisFlow
