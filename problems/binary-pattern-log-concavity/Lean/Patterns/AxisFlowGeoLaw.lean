import Patterns.DensityDerivative
import Patterns.WeightedCutoff

/-!
# First and second derivatives at a geometric radius

The derivatives use q times ordinary differentiation.
The first quantity is the mean cost and the second is
the variance. They add when the mass functions multiply.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

structure GeoLaw (F E V : ℝ → ℝ) : Prop where
  pos : ∀ {q : ℝ}, 0 < q → q < 1 → 0 < F q
  first : ∀ {q : ℝ}, 0 < q → q < 1 → HasDerivAt F (E q*F q/q) q
  second : ∀ {q : ℝ}, 0 < q → q < 1 → HasDerivAt E (V q/q) q

theorem GeoLaw.one : GeoLaw (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro _ _ _; exact zero_lt_one
  · intro q _ _
    simpa only [zero_mul,zero_div] using hasDerivAt_const q (1:ℝ)
  intro q _ _
  simpa only [zero_div] using hasDerivAt_const q (0:ℝ)

theorem GeoLaw.times (h : GeoLaw F E V) (h' : GeoLaw G H W) :
    GeoLaw (fun q => F q*G q) (fun q => E q+H q) (fun q => V q+W q) := by
  refine ⟨fun {_} hq hu => mul_pos (h.pos hq hu) (h'.pos hq hu),?_,?_⟩
  · intro q hq hu
    convert (h.first hq hu).mul (h'.first hq hu) using 1
    ring
  intro q hq hu
  convert (h.second hq hu).add (h'.second hq hu) using 1
  ring

theorem ordinary_law (hp : 0 < p) :
    GeoLaw (words p) (fun q => 1+mean p q) (variance p) := by
  refine ⟨fun {_} hq hu => words_pos hp hq hu,fun {_} hq hu => words_deriv hp hq hu,?_⟩
  intro q hq hu
  exact (mean_deriv hp hq hu).const_add 1

end Patterns.Weighted.AxisFlow
