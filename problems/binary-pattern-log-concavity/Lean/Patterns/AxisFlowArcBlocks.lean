import Patterns.AxisFlowArcCoordinates

/-!
# A gap and its slope from three triples

The same four bilinear products suffice for either
direction. The first triple is the count, the second
the displacement and the third the marked response.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def arcScore (k : ℕ) (x : ℝ) (f : ArcTriple) :=
  ((k:ℝ)+1)/x^2*f.pair f x

def arcSlope (k : ℕ) (x w : ℝ) (f g h : ArcTriple) :=
  ((k:ℝ)+1)/x^2*(2*(h.mid*f.pair f x-f.pair h x) -
    w*(g.pair g x-g.mid^2*f.pair f x))

theorem ArcPanel.score (hx : 0 < x) (hi : 0 < c.row z c.k) :
    arcScore c.k x (arcTriple c.k x (A.val c z)) = c.gap z := by
  change ((c.k:ℝ)+1)/x^2 * arcBilinear c.k x (A.val c z) (A.val c z) = _
  rw [arc_diagonal hx,A.center hi,A.product,one_pow,← mul_assoc,
    div_mul_cancel₀ _ (pow_pos hx _).ne',Center.gap]

theorem ArcPanel.slope (hx : 0 < x) (hi : 0 < c.row z c.k) :
    arcSlope c.k x (A.adjust/A.amplify) (arcTriple c.k x (A.val c z))
      (arcTriple c.k x (A.change c z)) (arcTriple c.k x (A.response c z)) =
      A.estimate c z := by
  let f := A.val c z
  let g := A.change c z
  let h := A.response c z
  change ((c.k:ℝ)+1)/x^2*(2*(h c.k*arcBilinear c.k x f f-arcBilinear c.k x f h) -
    A.adjust/A.amplify*(arcBilinear c.k x g g-g c.k^2*arcBilinear c.k x f f)) = _
  have hf : f c.k = 1 := A.center hi
  rw [← arc_linear_pair hx hf,← arc_remainder_pair hx hf]
  change _ = ((c.k:ℝ)+1)*(arcLinear c.k f h-A.adjust*(arcRemainder c.k f g/A.amplify))
  have ha := A.amplify_pos
  field_simp
  <;> ring

end Patterns.Weighted.AxisFlow
